/* The routines in C of JsonLib. Each one is `@[extern]` on a definition in Lean, which is its meaning and what the proofs see, and
   must give what that definition gives for every input: the comment above each names it. `Routines.lean` compares the two
   (`lake test`). Only the fast mode, `lake -R -K cRoutines=true build`, compiles this file; by default the library is all in Lean. The
   style is that of the C of Lean core for `ByteArray.copySlice` (`lean_byte_array_copy_slice`): borrowed arguments, `size_t` for
   `USize`, objects only through `lean.h`.
   Some routines use vector instructions of x86-64; see "Vector instructions" below.

   Sizes and offsets: each computation of a size, a capacity or an offset says beside it why it cannot wrap around
   (docs/documentation/routines.md, "Sizes and offsets"). `assert` is that of `lean.h`: it checks only without `-DNDEBUG`, which
   is the build with the sanitizers (`-K sanitize=true`). */
#include <lean/lean.h>

/* A 64-bit target: positions and sizes are `size_t` of 64 bits, a scalar `Nat` holds up to 2^63 - 1, so that the entries of the
   index (below 2^63) are boxed as they are, and the bounds below hold. Lean's own releases are all for such targets. */
_Static_assert(sizeof(size_t) == 8 && sizeof(void *) == 8, "the routines in C are for 64-bit targets");

/* ---- Vector instructions ----

   On x86-64 with clang, which the toolchain of Lean is, some routines look at 16 bytes at a time with SSE2, which every such
   processor has, and at 32 with AVX2 where the processor has it: level 1 and level 2. Which is decided once, at the first call,
   from the instruction CPUID, and kept in a variable, which each routine tests (no indirect functions, which only ELF and the GNU
   C library have). Elsewhere (ARM, macOS on ARM, other compilers), and at level 0, the same routines go byte by byte, or eight
   bytes at a time in a word, in plain C. The tests run them at every level the processor has (`Routines.lean`). The toolchain of
   Lean has no headers for the instructions, so they are written with the vector types and builtins of clang. */

#if defined(__x86_64__) && defined(__clang__)
#define JSON_LIB_X86 1
typedef signed char v16 __attribute__((vector_size(16)));
typedef unsigned char u16v __attribute__((vector_size(16)));
typedef signed char v32 __attribute__((vector_size(32)));
typedef unsigned char u32v __attribute__((vector_size(32)));
typedef long long q32 __attribute__((vector_size(32)));
#else
#define JSON_LIB_X86 0
#endif

/* 0: no vector instructions (plain C), 1: SSE2, 2: AVX2; -1 before the first call. It is set once, and never changed after:
   several threads may set it at once, all to the same value (relaxed atomic reads and writes). */
static int vector_level = -1;

/* AVX2 if the processor has it (CPUID leaf 7, EBX bit 5) and the system saves its registers (OSXSAVE, and XCR0 bits 1 and 2), with
   POPCNT (leaf 1, ECX bit 23), which `copy_count_avx2` uses too. */
static int detect_level(void) {
#if JSON_LIB_X86
    unsigned a, b, c, d;
    __asm__("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(0), "c"(0));
    if (a < 7) return 1;
    __asm__("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(1), "c"(0));
    if (!(c & (1u << 27)) || !(c & (1u << 28)) || !(c & (1u << 23))) return 1; /* OSXSAVE, AVX, POPCNT */
    unsigned lo, hi;
    __asm__("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    if ((lo & 6) != 6) return 1;
    __asm__("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(7), "c"(0));
    return (b >> 5) & 1 ? 2 : 1;
#else
    return 0;
#endif
}

static inline int level(void) {
    int v = __atomic_load_n(&vector_level, __ATOMIC_RELAXED);
    if (LEAN_UNLIKELY(v < 0)) {
        v = detect_level();
        __atomic_store_n(&vector_level, v, __ATOMIC_RELAXED);
    }
    return v;
}

/* For the tests (`Routines.lean`): a level asked for, at most the one found. The routines at that level are called with it as an
   argument (at the end of the file); nothing global is changed. */
static inline int at_most(uint8_t want) {
    int v = level();
    return want < v ? want : v;
}

#if JSON_LIB_X86
#define AVX2 __attribute__((target("avx2"), always_inline)) static inline
AVX2 u32v splat(unsigned char c) { return (u32v){0} + c; }
AVX2 u32v shuffle(u32v table, u32v index) { return (u32v)__builtin_ia32_pshufb256((v32)table, (v32)index); }
AVX2 unsigned mask(u32v v) { return (unsigned)__builtin_ia32_pmovmskb256((v32)v); }
static inline u16v splat16(unsigned char c) { return (u16v){0} + c; }
static inline unsigned mask16(u16v v) { return (unsigned)__builtin_ia32_pmovmskb128((v16)v) & 0xFFFF; }

/* UTF-8 checked 32 bytes at a time, after J. Keiser and D. Lemire, "Validating UTF-8 in less than one instruction per byte"
   (Software: Practice and Experience, 2021): three lookups in tables of 16 bytes, by the high half of the byte before, its low
   half, and the high half of the byte itself, give a bit for each kind of error that the two bytes may show; the third and fourth
   bytes of a character are recognised from the bytes two and three places before. The bits of the tables are written out here
   from RFC 3629. See CREDITS.md. */
enum {
    TOO_SHORT = 1 << 0,  /* a first byte of two or more, then not a continuation */
    TOO_LONG = 1 << 1,   /* ASCII, then a continuation */
    OVERLONG_3 = 1 << 2, /* E0, then 80..9F */
    TOO_LARGE = 1 << 3,  /* F4, then 90..BF; or F5..FF, then a continuation */
    SURROGATE = 1 << 4,  /* ED, then A0..BF */
    OVERLONG_2 = 1 << 5, /* C0 or C1, then a continuation */
    BIT6 = 1 << 6,       /* F0, then 80..8F (overlong); F5..FF, then 80..8F (too large) */
    TWO_CONTS = 1 << 7,  /* a continuation, then a continuation: right only as the third or fourth byte */
    CARRY = TOO_SHORT | TOO_LONG | TWO_CONTS,
    /* by the high half of the first byte */
    L1 = TOO_LONG, L2 = TWO_CONTS, L3 = TOO_SHORT | OVERLONG_2, L4 = TOO_SHORT, L5 = TOO_SHORT | OVERLONG_3 | SURROGATE,
    L6 = TOO_SHORT | TOO_LARGE | BIT6,
    /* by its low half */
    M0 = CARRY | OVERLONG_3 | OVERLONG_2 | BIT6, M1 = CARRY | OVERLONG_2, M2 = CARRY, M4 = CARRY | TOO_LARGE,
    M5 = CARRY | TOO_LARGE | BIT6, MD = CARRY | TOO_LARGE | BIT6 | SURROGATE,
    /* by the high half of the second byte */
    S0 = TOO_SHORT, S8 = TOO_LONG | OVERLONG_2 | TWO_CONTS | OVERLONG_3 | BIT6,
    S9 = TOO_LONG | OVERLONG_2 | TWO_CONTS | OVERLONG_3 | TOO_LARGE, SA = TOO_LONG | OVERLONG_2 | TWO_CONTS | SURROGATE | TOO_LARGE,
};

/* The bytes 1, 2 and 3 places before those of `v`, the first from `prev`. */
AVX2 u32v back(u32v v, u32v prev, int n) {
    v32 s = (v32)__builtin_ia32_permti256((q32)prev, (q32)v, 0x21);
    return n == 1 ? (u32v)__builtin_ia32_palignr256((v32)v, s, 15)
         : n == 2 ? (u32v)__builtin_ia32_palignr256((v32)v, s, 14)
                  : (u32v)__builtin_ia32_palignr256((v32)v, s, 13);
}

/* Not 0 if the bytes `v`, after `prev`, are not right as UTF-8 (a character may go on into the next block). */
AVX2 u32v utf8_errors(u32v v, u32v prev) {
    u32v const first_high = {L1, L1, L1, L1, L1, L1, L1, L1, L2, L2, L2, L2, L3, L4, L5, L6,
                             L1, L1, L1, L1, L1, L1, L1, L1, L2, L2, L2, L2, L3, L4, L5, L6};
    u32v const first_low = {M0, M1, M2, M2, M4, M5, M5, M5, M5, M5, M5, M5, M5, MD, M5, M5,
                            M0, M1, M2, M2, M4, M5, M5, M5, M5, M5, M5, M5, M5, MD, M5, M5};
    u32v const second_high = {S0, S0, S0, S0, S0, S0, S0, S0, S8, S9, SA, SA, S0, S0, S0, S0,
                              S0, S0, S0, S0, S0, S0, S0, S0, S8, S9, SA, SA, S0, S0, S0, S0};
    u32v p1 = back(v, prev, 1);
    u32v sc = shuffle(first_high, p1 >> 4) & shuffle(first_low, p1 & 0x0F) & shuffle(second_high, v >> 4);
    u32v third = __builtin_elementwise_sub_sat(back(v, prev, 2), splat(0xE0 - 0x80));
    u32v fourth = __builtin_elementwise_sub_sat(back(v, prev, 3), splat(0xF0 - 0x80));
    return ((third | fourth) & 0x80) ^ sc;
}
#endif

/* ---- Strings from bytes ---- */

/* Bytes from 0x80 to 0xBF, the continuations of characters, in a word of eight bytes: those whose bit 7 is 1 and bit 6 is 0. */
static inline unsigned continuations(uint64_t x) {
    return (unsigned)__builtin_popcountll(x & ~(x << 1) & 0x8080808080808080ULL);
}

#if JSON_LIB_X86
/* `copy_count`, 32 bytes at a time. */
__attribute__((target("avx2,popcnt"))) static size_t copy_count_avx2(uint8_t * o, uint8_t const * d, size_t n) {
    size_t c = 0, k = 0;
    for (; n - k >= 32; k += 32) {
        v32 v;
        __builtin_memcpy(&v, d + k, 32);
        __builtin_memcpy(o + k, &v, 32);
        c += (size_t)__builtin_popcount((unsigned)__builtin_ia32_pmovmskb256(v < (v32){0} - 64));
    }
    for (; n - k >= 8; k += 8) {
        uint64_t x;
        __builtin_memcpy(&x, d + k, 8);
        __builtin_memcpy(o + k, &x, 8);
        c += continuations(x);
    }
    for (; k < n; k++) { o[k] = d[k]; c += (d[k] & 0xC0) == 0x80; }
    return c;
}
#endif

/* The `n` bytes at `d` copied to `o`, and how many of them are continuations: eight at a time. */
static size_t copy_count(uint8_t * o, uint8_t const * d, size_t n, int lv) {
    (void)lv;
#if JSON_LIB_X86
    if (n >= 32 && lv >= 2) return copy_count_avx2(o, d, n);
#endif
    size_t c = 0, k = 0;
    for (; n - k >= 8; k += 8) {
        uint64_t x;
        __builtin_memcpy(&x, d + k, 8);
        __builtin_memcpy(o + k, &x, 8);
        c += continuations(x);
    }
    for (; k < n; k++) { o[k] = d[k]; c += (d[k] & 0xC0) == 0x80; }
    return c;
}

/* The `n` bytes at `d`, which are UTF-8, as a new string: one allocation and one pass, which copies the bytes and counts the
   characters, that is the bytes that are not 10xxxxxx. */
static lean_obj_res make_string(uint8_t const * d, size_t n, int lv) {
    /* `n` is at most the size of a byte array that exists, below 2^63, so `n + 1` does not wrap */
    lean_object * r = lean_alloc_string(n + 1, n + 1, 0);
    uint8_t * o = (uint8_t *)lean_to_string(r)->m_data;
    size_t c = copy_count(o, d, n, lv);
    o[n] = 0;
    lean_to_string(r)->m_length = n - c;
    return r;
}

/* Whether the `n` bytes at `d` are UTF-8, as `ByteArray.validateUTF8` decides (RFC 3629: shortest forms only, no surrogates,
   nothing above U+10FFFF). Sixteen ASCII bytes at a time, otherwise one character at a time. */
#if JSON_LIB_X86
/* `is_utf8`, 32 bytes at a time. */
__attribute__((target("avx2"))) static int is_utf8_avx2(uint8_t const * d, size_t n) {
    u32v prev = {0}, errors = {0};
    unsigned prev_high = 0;
    size_t k = 0;
    for (; n - k >= 32; k += 32) {
        u32v v;
        __builtin_memcpy(&v, d + k, 32);
        unsigned high = mask(v);
        if (high | prev_high) errors |= utf8_errors(v, prev);
        prev = v;
        prev_high = high;
    }
    /* the last bytes followed by zeros, which are ASCII: a character cut by the end is an error */
    uint8_t tail[32] = {0};
    __builtin_memcpy(tail, d + k, n - k);
    u32v v;
    __builtin_memcpy(&v, tail, 32);
    unsigned high = mask(v);
    if (high | prev_high) errors |= utf8_errors(v, prev);
    if (high) errors |= utf8_errors((u32v){0}, v);
    return mask((u32v)(errors != 0)) == 0;
}
#endif

static int is_utf8(uint8_t const * d, size_t n, int lv) {
    (void)lv;
#if JSON_LIB_X86
    if (n >= 32 && lv >= 2) return is_utf8_avx2(d, n);
#endif
    size_t k = 0;
    while (k < n) {
        if (n - k >= 16) {
            uint64_t x, y;
            __builtin_memcpy(&x, d + k, 8);
            __builtin_memcpy(&y, d + k + 8, 8);
            if (((x | y) & 0x8080808080808080ULL) == 0) { k += 16; continue; }
        }
        uint8_t b = d[k];
        if (b < 0x80) { k++; continue; }
        size_t m; /* the bytes after the first */
        uint8_t lo = 0x80, hi = 0xBF; /* the bounds of the second byte */
        if (b >= 0xC2 && b <= 0xDF) m = 1;
        else if (b >= 0xE0 && b <= 0xEF) { m = 2; if (b == 0xE0) lo = 0xA0; if (b == 0xED) hi = 0x9F; }
        else if (b >= 0xF0 && b <= 0xF4) { m = 3; if (b == 0xF0) lo = 0x90; if (b == 0xF4) hi = 0x8F; }
        else return 0;
        if (n - k <= m) return 0;
        if (d[k + 1] < lo || d[k + 1] > hi) return 0;
        for (size_t t = 2; t <= m; t++) if ((d[k + t] & 0xC0) != 0x80) return 0;
        k += m + 1;
    }
    return 1;
}

/* `JsonLib.Internal.sliceC a i j` = `slice a i j` (`JsonLib/Internal/Text.lean`): the bytes from `i` to `j` (to the end of `a` if `j`
   is beyond it, none if `i ≥ j`) as a string if they are UTF-8, otherwise "". */
LEAN_EXPORT __attribute__((flatten)) lean_obj_res json_lib_slice(b_lean_obj_arg a, size_t i, size_t j) {
    size_t size = lean_sarray_size(a);
    /* `j` cut to the size, then `i < j <= size` whenever `n > 0`: `j - i` does not wrap, and `d + n` stays in the array */
    if (j > size) j = size;
    size_t n = i < j ? j - i : 0;
    uint8_t const * d = lean_sarray_cptr(a) + (n ? i : 0);
    int lv = level();
    if (!is_utf8(d, n, lv)) return lean_mk_string("");
    return make_string(d, n, lv);
}

/* A position given as `Nat`: one that is not a scalar is beyond every array. A scalar is below 2^63, so `lean_unbox` gives it
   exactly as a `size_t`; SIZE_MAX is beyond every array, as no array has 2^64 - 1 bytes. */
static inline size_t position(b_lean_obj_arg n) { return lean_is_scalar(n) ? lean_unbox(n) : SIZE_MAX; }

/* `JsonLib.Internal.extractStringC a i j h` = `extractString a i j h` = `String.fromUTF8 (a.extract i j) h`
   (`JsonLib/Internal/Text.lean`): the bytes from `i` to `j`, which are UTF-8 (`h`, which is not passed), as a string. */
LEAN_EXPORT __attribute__((flatten)) lean_obj_res json_lib_extract(b_lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    size_t size = lean_sarray_size(a);
    size_t b = position(i), e = position(j);
    if (e > size) e = size; /* as in `json_lib_slice` */
    size_t n = b < e ? e - b : 0;
    return make_string(lean_sarray_cptr(a) + (n ? b : 0), n, level());
}

/* `JsonLib.Internal.ofBytesC b` = `ofBytes b` (`JsonLib/Internal/Text.lean`): the bytes as a string if they are UTF-8, otherwise "".
   The decoding of strings with escapes ends with it. */
static inline lean_obj_res of_bytes(b_lean_obj_arg b, int lv) {
    size_t n = lean_sarray_size(b);
    uint8_t const * d = lean_sarray_cptr(b);
    if (!is_utf8(d, n, lv)) return lean_mk_string("");
    return make_string(d, n, lv);
}

LEAN_EXPORT __attribute__((flatten)) lean_obj_res json_lib_of_bytes(b_lean_obj_arg b) { return of_bytes(b, level()); }

/* ---- Digits ---- */

/* Two digits for each division by 100, from a table: A. Alexandrescu, "Three Optimization Tips for C++" (2012), and `digits2` of
   the {fmt} library (https://github.com/fmtlib/fmt). See CREDITS.md. */
static char const pairs[201] =
    "00010203040506070809101112131415161718192021222324252627282930313233343536373839"
    "40414243444546474849505152535455565758596061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

/* The `n` ASCII bytes at `p` after `s`: in place if `s` is not shared and has room, otherwise through `lean_string_append`. */
static lean_obj_res push_ascii(lean_obj_arg s, char const * p, size_t n) {
    if (LEAN_LIKELY(lean_is_exclusive(s))) {
        lean_string_object * o = lean_to_string(s);
        size_t size = o->m_size; /* with the terminating NUL */
        /* `n` is at most 44 (the callers' buffers) and `size <= m_capacity` < 2^63: no wrap */
        if (LEAN_LIKELY(size + n <= o->m_capacity)) {
            __builtin_memcpy(o->m_data + size - 1, p, n);
            o->m_data[size - 1 + n] = 0;
            o->m_size = size + n;
            o->m_length += n;
            return s;
        }
    }
    lean_object * t = lean_mk_string_unchecked(p, n, n);
    s = lean_string_append(s, t);
    lean_dec_ref(t);
    return s;
}

/* The digits of `u` before `end`, the first at the returned position. */
static char * digits(char * end, uint64_t u) {
    while (u >= 100) {
        uint64_t q = u / 100;
        end -= 2;
        __builtin_memcpy(end, pairs + 2 * (u - 100 * q), 2);
        u = q;
    }
    if (u >= 10) { end -= 2; __builtin_memcpy(end, pairs + 2 * u, 2); }
    else *--end = (char)('0' + u);
    return end;
}

/* `JsonLib.Internal.pushIntegerC s u` = `pushInteger s u` (`JsonLib/Internal/Write.lean`): `s` and the decimal digits of `u`. */
LEAN_EXPORT lean_obj_res json_lib_push_digits(lean_obj_arg s, uint64_t u) {
    char buffer[20]; /* a `uint64_t` has at most 20 digits */
    char * p = digits(buffer + 20, u);
    return push_ascii(s, p, (size_t)(buffer + 20 - p));
}

/* `JsonLib.Internal.pushPointC s u f` = `pushPoint s u f` (`JsonLib/Internal/Write.lean`): `s`, the digits of `u / 10^f`, a point,
   and the last `f` digits of `u`, with zeros in front. */
LEAN_EXPORT lean_obj_res json_lib_push_point(lean_obj_arg s, uint64_t u, b_lean_obj_arg fo) {
    size_t f = position(fo);
    /* at most 22 bytes: with `f = 20`, the point, 20 places and the digit 0 of `u / 10^f` (as `u < 10^20`); with `f < 20`, the
       `f` places, the point and at most `20 - f` digits, so 21 (beyond 20 places, only the places are in the buffer) */
    char buffer[44];
    char * end = buffer + 44;
    char * p = end;
    /* The last digits, at most 20 (`u < 10^20`), with zeros in front: two at a time, then one. */
    size_t g = f < 20 ? f : 20;
    for (; g >= 2; g -= 2) { uint64_t q = u / 100; p -= 2; __builtin_memcpy(p, pairs + 2 * (u - 100 * q), 2); u = q; }
    if (g == 1) { *--p = (char)('0' + u % 10); u /= 10; }
    if (f > 20) { /* "0.", the zeros beyond the 20 digits, and these */
        s = push_ascii(s, "0.", 2);
        for (size_t k = 20; k < f; k++) s = push_ascii(s, "0", 1);
        return push_ascii(s, p, (size_t)(end - p));
    }
    *--p = '.';
    p = digits(p, u);
    return push_ascii(s, p, (size_t)(end - p));
}

/* ---- Names ---- */

/* `JsonLib.Internal.equalFromC a i s j` = `equalFrom a i s j` (`JsonLib/Internal/Text.lean`): the bytes of `s` from `j` on are those of
   `a` from `i` on, where a byte beyond the end of `a` counts as 0 and positions wrap around as `USize` does. */
LEAN_EXPORT uint8_t json_lib_equal_from(b_lean_obj_arg a, size_t i, b_lean_obj_arg s, b_lean_obj_arg jo) {
    size_t n = lean_string_size(s) - 1;
    size_t j = position(jo);
    if (j >= n) return 1;
    size_t m = n - j;
    size_t size = lean_sarray_size(a);
    uint8_t const * d = lean_sarray_cptr(a);
    uint8_t const * t = (uint8_t const *)lean_string_cstr(s) + j;
    /* `j < n` so `m = n - j` does not wrap; `size - i` is computed only for `i <= size`, without an addition that could wrap */
    if (i <= size && m <= size - i) {
        /* Most names are short: two loads that overlap where the length is not a power of two, and no call. */
        uint8_t const * x = d + i;
        if (m >= 8) {
            if (m > 16) return __builtin_memcmp(x, t, m) == 0;
            uint64_t a0, a1, b0, b1;
            __builtin_memcpy(&a0, x, 8); __builtin_memcpy(&b0, t, 8);
            __builtin_memcpy(&a1, x + m - 8, 8); __builtin_memcpy(&b1, t + m - 8, 8);
            return ((a0 ^ b0) | (a1 ^ b1)) == 0;
        }
        if (m >= 4) {
            uint32_t a0, a1, b0, b1;
            __builtin_memcpy(&a0, x, 4); __builtin_memcpy(&b0, t, 4);
            __builtin_memcpy(&a1, x + m - 4, 4); __builtin_memcpy(&b1, t + m - 4, 4);
            return ((a0 ^ b0) | (a1 ^ b1)) == 0;
        }
        uint32_t r = x[0] ^ t[0];
        if (m > 1) r |= (uint32_t)(x[1] ^ t[1]) | (uint32_t)(x[m - 1] ^ t[m - 1]);
        return r == 0;
    }
    for (size_t k = 0; k < m; k++) {
        size_t p = i + k; /* wraps around at 2^64 on purpose, as `USize` addition in the definition does */
        if ((p < size ? d[p] : 0) != t[k]) return 0;
    }
    return 1;
}

/* ---- Repeated names ----

   `JsonLib.Internal.unsureObjectC a t p` = `unsureObject a t p` (`JsonLib/Internal/Refuse.lean`): the first object from the entry
   `p` on of which `scanNames` does not see that its names are distinct, and the size of `t` if there is none. The entries are read
   as the words they box: every scalar entry is below 2^63, where `restOf x` is `x >> 41` and `firstOf x` is `x & (2^41 - 1)`.
   Where an entry is not a scalar, where `p` is not, or where a name that is compared reaches beyond the text, it calls
   `unsureObjectLean`, which is `unsureObject` compiled from Lean, from the entry it has come to: `unsureObject a t p` is
   `unsureObject a t (p + 1)` for each entry `p` that it passes. Positions are below the size of `t`, and each `rest` below 2^22, so
   that no sum below wraps around. */

extern lean_obj_res json_lib_unsure_object_lean(lean_obj_arg a, lean_obj_arg t, lean_obj_arg p);

/* `sizeAt t q` from the entry `y` at `q` (0 beyond the end): its `rest` for an array or an object, else 1. */
static inline size_t names_size(uint64_t y) { uint64_t k = y & 7; return (k == 2 || k == 3) ? (size_t)(y >> 41) : 1; }

/* `after t (q + 1)`: the name after the one at `q`, past its value. `q + 1 <= n`. */
static inline size_t names_next(lean_object * const * e, size_t n, size_t q, int * bad) {
    size_t v = q + 1;
    if (v >= n) return v + 1;
    lean_object * o = e[v];
    if (!lean_is_scalar(o)) { *bad = 1; return 0; }
    return v + names_size(lean_unbox(o));
}

/* `compareNames a t p q` for the entries `x` at `p` and `y` at `q`: 1 if the two names have the same length and bytes, else 0. */
static inline size_t names_compare(uint8_t const * d, size_t size, uint64_t x, uint64_t y, int * bad) {
    size_t i = (size_t)((x & 0x1FFFFFFFFFFULL) >> 3) + 1;
    size_t j = (size_t)((y & 0x1FFFFFFFFFFULL) >> 3) + 1;
    size_t sx = (size_t)(2 * (i - 1) + (x >> 41)) / 2, sy = (size_t)(2 * (j - 1) + (y >> 41)) / 2;
    size_t m = (sx ? sx - 1 : 0) - i; /* wraps around as `USize` subtraction in the definition does */
    if (m != (sy ? sy - 1 : 0) - j) return 0;
    if (i > size || m > size - i || j > size || m > size - j) { *bad = 1; return 0; }
    return __builtin_memcmp(d + i, d + j, m) == 0;
}

/* `earlierSameFast a t p first` for the entry `x` at `p`: 1 if a name before it is the same, 2 if two names of the same length of
   more than 126 bytes would have to be compared, else 0. */
static inline size_t names_earlier(uint8_t const * d, size_t size, lean_object * const * e, size_t n, size_t p, uint64_t x,
        size_t q, int * bad) {
    uint64_t rp = x >> 41;
    while (q < p) {
        lean_object * o = e[q]; /* q < p < n */
        if (!lean_is_scalar(o)) { *bad = 1; return 0; }
        uint64_t y = lean_unbox(o);
        uint64_t rq = y >> 41;
        if (rq != rp && rq != 0 && rp != 0) { q = names_next(e, n, q, bad); if (*bad) return 0; continue; }
        if (rp >= 256) return 2;
        size_t c = names_compare(d, size, x, y, bad);
        if (*bad) return 0;
        if (c) return 1;
        q = names_next(e, n, q, bad);
        if (*bad) return 0;
    }
    return 0;
}

/* `scanNames a t first stop first 0 0`: 0 if the names are distinct, 1 if undecided, `p + 2` if the name at `p` stands before. */
static inline size_t names_scan(uint8_t const * d, size_t size, lean_object * const * e, size_t n, size_t first, size_t stop,
        int * bad) {
    uint64_t mask = 0;
    size_t count = 0;
    size_t p = first;
    while (p < stop && p < n) {
        lean_object * o = e[p];
        if (!lean_is_scalar(o)) { *bad = 1; return 0; }
        uint64_t x = lean_unbox(o);
        uint64_t r = x >> 41;
        uint64_t v = 2 * ((x & 0x1FFFFFFFFFFULL) >> 3) + r; /* `stringAt` */
        if (!((x & 7) == 1 && v % 2 == 0 && v != 0 && r != 0 && count < 64)) return 1;
        /* `nameSig` */
        size_t i = (size_t)((x & 0x1FFFFFFFFFFULL) >> 3) + 1;
        uint64_t len = r / 2 >= 2 ? r / 2 - 2 : 0;
        uint64_t sig = r;
        if (len != 0) {
            size_t k = i + (size_t)(len - 1);
            sig += 7 * (uint64_t)(i < size ? d[i] : 0) + 31 * (uint64_t)(k < size ? d[k] : 0);
        }
        sig %= 63;
        size_t next = names_next(e, n, p, bad);
        if (*bad) return 0;
        if ((mask >> sig) & 1) {
            size_t c = names_earlier(d, size, e, n, p, x, first, bad);
            if (*bad) return 0;
            if (c == 1) return p + 2;
            if (c != 0) return 1;
        } else mask |= (uint64_t)1 << sig;
        count++;
        p = next;
    }
    return 0;
}

LEAN_EXPORT lean_obj_res json_lib_unsure_object(b_lean_obj_arg a, b_lean_obj_arg t, b_lean_obj_arg po) {
    size_t n = lean_array_size(t);
    if (!lean_is_scalar(po)) { lean_inc(a); lean_inc(t); lean_inc(po); return json_lib_unsure_object_lean(a, t, po); }
    size_t p = lean_unbox(po);
    lean_object * const * e = lean_array_cptr(t);
    uint8_t const * d = lean_sarray_cptr(a);
    size_t size = lean_sarray_size(a);
    for (; p < n; p++) {
        lean_object * o = e[p];
        if (!lean_is_scalar(o)) goto slow;
        uint64_t x = lean_unbox(o);
        if ((x & 7) != 3) continue;
        int bad = 0;
        size_t r = names_scan(d, size, e, n, p + 1, p + (size_t)(x >> 41), &bad);
        if (bad) goto slow;
        if (r != 0) return lean_usize_to_nat(p);
    }
    return lean_usize_to_nat(n);
slow:
    lean_inc(a); lean_inc(t);
    return json_lib_unsure_object_lean(a, t, lean_usize_to_nat(p));
}

/* ---- Strings written ---- */

/* `s` with room for `extra` more bytes, not shared: `s` itself if it is not shared and has the room, otherwise a copy whose
   capacity is the old capacity plus the size wanted, as the runtime grows a string (`string_ensure_capacity`), and at least
   `ROOM_JUMP_TO` once it is beyond `ROOM_JUMP_FROM`. Used by `push_string_core` (`json_lib_push_string`) and by the routine
   for runs.

   The jump is for the allocator of Lean (mimalloc 3). It keeps blocks of up to 512 KiB in pages of 512 KiB or 4 MiB, each for
   blocks of one size. A text that is written grows through several of these sizes, one block of each, and leaves each page
   empty; the allocator gives the page back, and the next write may get a page at another place, which it touches for the first
   time. So the memory in use grew by up to 12 MiB after the first write of a text of 2 MB (#205). A block above 512 KiB is a page
   of its own; with the jump, that growth is gone where these routines grow the text (`docs/proposals/performance.md`, W7). */
#define ROOM_JUMP_FROM ((size_t)64 * 1024)
#define ROOM_JUMP_TO ((size_t)640 * 1024)
static lean_obj_res with_room(lean_obj_arg s, size_t extra) {
    lean_string_object * o = lean_to_string(s);
    size_t size = o->m_size; /* with the terminating NUL; 1 <= size <= m_capacity, as for every string of Lean */
    /* `m_capacity - size` cannot wrap (size <= m_capacity), and the comparison does not add, so a large `extra` cannot pass */
    if (LEAN_LIKELY(lean_is_exclusive(s) && extra <= o->m_capacity - size)) return s;
    /* the sizes and capacities of strings that exist are below 2^63 (memory), and `extra` is the size of a string plus a few
       bytes, so `want` does not wrap; the capacity is saturated, and `lean_alloc_string` adds its header with a checked addition,
       which stops the program (as for every allocation of Lean) where it would wrap */
    size_t want = lean_usize_add_checked(size, extra), capacity = o->m_capacity + want;
    if (capacity < want) capacity = want;
    /* the jump only raises a capacity between the two bounds, so `capacity >= want` still holds */
    if (capacity > ROOM_JUMP_FROM && capacity < ROOM_JUMP_TO) capacity = ROOM_JUMP_TO;
    lean_object * r = lean_alloc_string(size, capacity, o->m_length);
    __builtin_memcpy(lean_to_string(r)->m_data, o->m_data, size);
    lean_dec_ref(s);
    return r;
}

/* The second character of the escape of a byte, or 0 for those written as `\u00XX`; for the bytes that are copied it is not used. */
static char const short_escape[128] = {
    ['"'] = '"', ['\\'] = '\\', ['\n'] = 'n', ['\t'] = 't', ['\r'] = 'r', ['\b'] = 'b', ['\f'] = 'f'};

static char const hex_digits[] = "0123456789abcdef";

/* Whether the 16 bytes at `x` are all copied (`isCopied`): none below 0x20, no `"` or `\`, and none from 0x80 on if `high` is 0x80.
   Written as a plain loop, which the C compiler turns into instructions on 16 bytes at a time. */
static inline int copied16(uint8_t const * x, uint8_t high) {
    uint8_t f = 0;
    for (int k = 0; k < 16; k++) {
        uint8_t b = x[k];
        f |= (uint8_t)((b < 0x20) | (b == 0x22) | (b == 0x5C) | ((b & high) != 0));
    }
    return f == 0;
}

static inline char * put_unit(char * p, uint32_t u) {
    p[0] = '\\'; p[1] = 'u';
    p[2] = hex_digits[(u >> 12) & 15]; p[3] = hex_digits[(u >> 8) & 15]; p[4] = hex_digits[(u >> 4) & 15]; p[5] = hex_digits[u & 15];
    return p + 6;
}

/* `JsonLib.Internal.pushStringC ascii out s` = `pushString ascii out s` (`JsonLib/Internal/Write.lean`): `out`, a quotation mark, the
   characters of `s` with the escapes of JSON (`\uXXXX` with small letters for other control characters, and with `ascii` for all
   characters from U+0080 on, in two halves from U+10000 on), and a quotation mark. Room is made for the string without escapes, and
   more only when an escape needs it. */
static inline __attribute__((always_inline)) lean_obj_res push_string_core(uint8_t ascii, lean_obj_arg out, b_lean_obj_arg s) {
    size_t n = lean_string_size(s) - 1;
    uint8_t const * src = (uint8_t const *)lean_string_cstr(s);
    uint8_t const * end = src + n;
    uint8_t const high = ascii ? 0x80 : 0;
    out = with_room(out, n + 3);
    lean_string_object * o = lean_to_string(out);
    size_t length = o->m_length, before = o->m_size;
    char * p = o->m_data + o->m_size - 1;
    char * limit = o->m_data + o->m_capacity - 1; /* room for the NUL */
    /* `p <= limit` always: `with_room` above made room for `n + 2` bytes after the NUL, and `ROOM(k)` makes room for `k` before
       `k` bytes are written; so `limit - p` is not negative, and the cast to `size_t` is exact. `k` is at most a run of `s`
       plus 1, or 13. `p - o->m_data` is below the capacity. */
#define ROOM(k) do { if ((size_t)(limit - p) < (size_t)(k)) { \
        o->m_size = (size_t)(p - o->m_data) + 1; out = with_room(out, (k) + 1); o = lean_to_string(out); \
        p = o->m_data + o->m_size - 1; limit = o->m_data + o->m_capacity - 1; } \
        assert(p <= limit && (size_t)(limit - p) >= (size_t)(k)); } while (0)
    *p++ = '"';
    while (src < end) {
        uint8_t const * run = src;
        while (end - src >= 16 && copied16(src, high)) src += 16;
        while (src < end) {
            uint8_t b = *src;
            if (b < 0x20 || b == 0x22 || b == 0x5C || (b & high)) break;
            src++;
        }
        size_t r = (size_t)(src - run);
        ROOM(r + 1);
        __builtin_memcpy(p, run, r);
        p += r;
        if (src == end) break;
        uint8_t b = *src;
        ROOM(13);
        if (b < 0x80) {
            char e = short_escape[b];
            if (e) { p[0] = '\\'; p[1] = e; p += 2; } else p = put_unit(p, b);
            src++;
        } else { /* a character from U+0080 on, with `ascii`; `s` is UTF-8 */
            uint32_t c;
            if (b < 0xE0) { c = ((uint32_t)(b & 0x1F) << 6) | (src[1] & 0x3F); src += 2; }
            else if (b < 0xF0) { c = ((uint32_t)(b & 0x0F) << 12) | ((uint32_t)(src[1] & 0x3F) << 6) | (src[2] & 0x3F); src += 3; }
            else {
                c = ((uint32_t)(b & 0x07) << 18) | ((uint32_t)(src[1] & 0x3F) << 12) | ((uint32_t)(src[2] & 0x3F) << 6) | (src[3] & 0x3F);
                src += 4;
            }
            if (c < 0x10000) p = put_unit(p, c);
            else { p = put_unit(p, 0xD800 + ((c - 0x10000) >> 10)); p = put_unit(p, 0xDC00 + ((c - 0x10000) & 0x3FF)); }
        }
    }
#undef ROOM
    *p++ = '"';
    *p = 0;
    size_t size = (size_t)(p - o->m_data) + 1;
    /* Every byte written is a character, except the bytes 10xxxxxx of characters copied, which are those of `s` without `ascii`. */
    size_t written = size - before;
    o->m_size = size;
    o->m_length = length + written - (ascii ? 0 : (n - lean_string_len(s)));
    return out;
}

LEAN_EXPORT lean_obj_res json_lib_push_string(uint8_t ascii, lean_obj_arg out, b_lean_obj_arg s) {
    return push_string_core(ascii, out, s);
}

/* ---- Runs of scalars ----

   The routines for runs read the values of a tree as the compiler lays out `JsonLib.Json` (see "The layout of `Json` in memory"
   in README.md; `Routines.lean` checks each constructor): `null` is `lean_box(0)`; then the tags in the order of the declaration;
   `bool` has its value as a byte at offset 0 of the scalar area; `number` has the fields `coeff` and `exp` and the byte `neg`
   after them; `str` has its string as field 0. */
#define JSON_NULL 0
#define JSON_BOOL 1
#define JSON_NUMBER 2
#define JSON_STR 3
#define JSON_ARR 4
#define JSON_OBJ 5
#define JSON_NEG_OFFSET (sizeof(void *) * 2) /* after the two object fields of `number` */
_Static_assert(sizeof(lean_object *) == sizeof(void *), "an object field is one pointer");
_Static_assert(JSON_OBJ <= LeanMaxCtorTag, "the tags of Json are those of constructors");

static uint64_t const pow10s[20] = {1ULL, 10ULL, 100ULL, 1000ULL, 10000ULL, 100000ULL, 1000000ULL, 10000000ULL, 100000000ULL,
    1000000000ULL, 10000000000ULL, 100000000000ULL, 1000000000000ULL, 10000000000000ULL, 100000000000000ULL,
    1000000000000000ULL, 10000000000000000ULL, 100000000000000000ULL, 1000000000000000000ULL, 10000000000000000000ULL};

/* The number of decimal digits of `u < 2^63` (1 for 0). */
static inline int count_digits(uint64_t u) {
    uint64_t v = u | 1;
    int t = ((64 - __builtin_clzll(v)) * 1233) >> 12;
    return t - (v < pow10s[t]) + 1;
}

/* The 8 digits of `x < 10^8` at `p`, with zeros in front: the four pairs computed independently. */
static inline void put_eight(char * p, uint32_t x) {
    uint32_t a = x / 10000, b = x % 10000;
    __builtin_memcpy(p, pairs + 2 * (a / 100), 2);
    __builtin_memcpy(p + 2, pairs + 2 * (a % 100), 2);
    __builtin_memcpy(p + 4, pairs + 2 * (b / 100), 2);
    __builtin_memcpy(p + 6, pairs + 2 * (b % 100), 2);
}

/* The `n` digits of `u` (with zeros in front if it has fewer) at `p`; returns the end. Blocks of eight from the end. */
static inline char * put_digits(char * p, uint64_t u, int n) {
    char * end = p + n;
    char * q = end;
    while (q - p >= 8) { q -= 8; put_eight(q, (uint32_t)(u % 100000000)); u /= 100000000; }
    while (q - p >= 2) { uint64_t r = u % 100; u /= 100; q -= 2; __builtin_memcpy(q, pairs + 2 * r, 2); }
    if (q > p) *--q = (char)('0' + u % 10);
    return end;
}

/* `c · 10^x` with one digit before the point, as `pushScientific` (`n` digits in `c`). */
static inline char * put_scientific(char * p, uint64_t c, int n, int64_t x) {
    if (n == 1) *p++ = (char)('0' + c);
    else { uint64_t h = pow10s[n - 1]; *p++ = (char)('0' + c / h); *p++ = '.'; p = put_digits(p, c % h, n - 1); }
    int64_t y = x + (n - 1);
    *p++ = 'e';
    *p++ = y < 0 ? '-' : '+';
    uint64_t a = y < 0 ? (uint64_t)(-y) : (uint64_t)y;
    return put_digits(p, a, count_digits(a));
}

/* `pushParts … false (some 5000)` for `c < 2^63` and a small `e <= 20`, a scalar `Int`, so -2^31 <= e <= 20: at most 40 bytes.
   `c` has at most 19 digits. With `e >= 0`: `-`, 19 digits and at most 20 zeros (40). With `e < 0` and `f = -e`: tiny, so
   `-d.` with 18 digits, `e`, a sign and the at most 10 digits of `|e + 18| < 2^31 + 18` (33); `-0.` and `f <= 24` digits
   (`c >= 10^(f - 6)`, as it is not tiny) (27); or the digits of `c` with a point, and zeros in front if `c < 10^f` (22). */
static inline char * put_number(char * p, uint8_t neg, uint64_t c, int64_t e) {
    if (neg) *p++ = '-';
    int n = count_digits(c);
    if (e >= 0) {
        p = put_digits(p, c, n);
        if (e) { for (int64_t k = 0; k < e; k++) *p++ = '0'; }
        return p;
    }
    uint64_t f = (uint64_t)(-e);
    int tiny = f > 6 && (f - 6 >= 20 || c < pow10s[f - 6]);
    if (tiny) return put_scientific(p, c, n, e);
    /* not tiny: f ≤ 25 */
    if (f >= 20) { *p++ = '0'; *p++ = '.'; return put_digits(p, c, (int)f); }
    uint64_t h = pow10s[f];
    uint64_t q = c / h;
    p = put_digits(p, q, count_digits(q));
    *p++ = '.';
    return put_digits(p, c - q * h, (int)f);
}

/* `JsonLib.Internal.pushPartsOwned` (`Runs.lean`): `pushParts`; it takes all its arguments as its own. */
extern lean_obj_res json_lib_push_parts_lean(lean_obj_arg out, uint8_t neg, lean_obj_arg coeff, lean_obj_arg exp);

static inline lean_obj_res put_raw(lean_obj_arg out, char const * t, size_t n) {
    out = with_room(out, n + 1);
    lean_string_object * o = lean_to_string(out);
    __builtin_memcpy(o->m_data + o->m_size - 1, t, n);
    o->m_size += n; o->m_length += n;
    o->m_data[o->m_size - 1] = 0;
    return out;
}

/* `JsonLib.Internal.allCopiedOwned` (`Runs.lean`): `allCopied ascii s 0`; it takes `s` as its own. */
extern uint8_t json_lib_all_copied_lean(uint8_t ascii, lean_obj_arg s);

#define K8 0x0101010101010101ULL
/* Some byte of `w` needs an escape (`isCopied`): below 0x20, `"`, `\`, or (with `ascii`) from 0x80 on. Exact for whether there
   is one. */
static inline uint64_t bad8(uint64_t w, uint64_t high) {
    uint64_t x2 = w ^ (0x22 * K8), x3 = w ^ (0x5C * K8);
    uint64_t t = ((w - 0x20 * K8) & ~w) | ((x2 - K8) & ~x2) | ((x3 - K8) & ~x3);
    return (t & (0x80 * K8)) | (w & high);
}

/* Whether no byte of the `n ≤ 32` bytes at `x` needs an escape: words of 8 bytes, the last ones overlapping. */
static inline int short_copied(uint8_t const * x, size_t n, uint8_t ascii) {
    uint64_t high = ascii ? 0x80 * K8 : 0, f = 0, w;
    if (n >= 8) {
        size_t k = 0;
        for (; k + 8 <= n; k += 8) { __builtin_memcpy(&w, x + k, 8); f |= bad8(w, high); }
        if (k < n) { __builtin_memcpy(&w, x + n - 8, 8); f |= bad8(w, high); }
    } else if (n >= 4) {
        uint32_t a, b;
        __builtin_memcpy(&a, x, 4); __builtin_memcpy(&b, x + n - 4, 4);
        f = bad8((uint64_t)a | ((uint64_t)b << 32), high);
    } else if (n > 0) {
        w = (0x61 * K8 & ~0xFFFFFFULL) | (uint64_t)x[0] | ((uint64_t)x[n / 2] << 8) | ((uint64_t)x[n - 1] << 16);
        f = bad8(w, high);
    }
    return f == 0;
}

/* Copy `n` bytes; short ones by overlapping stores. */
static inline void copy_short(char * p, uint8_t const * x, size_t n) {
    if (n > 16) { __builtin_memcpy(p, x, n); return; }
    if (n >= 8) {
        uint64_t a, b;
        __builtin_memcpy(&a, x, 8); __builtin_memcpy(&b, x + n - 8, 8);
        __builtin_memcpy(p, &a, 8); __builtin_memcpy(p + n - 8, &b, 8);
    } else if (n >= 4) {
        uint32_t a, b;
        __builtin_memcpy(&a, x, 4); __builtin_memcpy(&b, x + n - 4, 4);
        __builtin_memcpy(p, &a, 4); __builtin_memcpy(p + n - 4, &b, 4);
    }
    else if (n > 0) { char a = (char)x[0], b = (char)x[n / 2], c = (char)x[n - 1]; p[0] = a; p[n / 2] = b; p[n - 1] = c; }
}

/* A string in a run: copied with its quotation marks if nothing in it needs an escape, otherwise `push_string_core`. */
static inline lean_obj_res put_string(uint8_t ascii, lean_obj_arg out, b_lean_obj_arg s, int comma) {
    size_t n = lean_string_size(s) - 1;
    uint8_t const * src = (uint8_t const *)lean_string_cstr(s);
    int plain;
    if (n <= 32) plain = short_copied(src, n, ascii);
    else { lean_inc_ref(s); plain = json_lib_all_copied_lean(ascii, s); }
    if (LEAN_LIKELY(plain)) {
        out = with_room(out, n + 4);
        lean_string_object * o = lean_to_string(out);
        char * p = o->m_data + o->m_size - 1;
        if (comma) *p++ = ',';
        *p++ = '"';
        copy_short(p, src, n);
        p += n;
        *p++ = '"';
        *p = 0;
        o->m_size = (size_t)(p - o->m_data) + 1;
        o->m_length += lean_string_len(s) + 2 + (comma ? 1 : 0);
        return out;
    }
    if (comma) out = put_raw(out, ",", 1);
    return push_string_core(ascii, out, s);
}

/* `JsonLib.Internal.scalarEndC values n i` = `scalarEnd values n i` (`JsonLib/Internal/Runs.lean`): the first position from `i`
   on that is not below `n` or the size, or holds an array or object (tags 4 and 5). */
LEAN_EXPORT lean_obj_res json_lib_scalar_end(b_lean_obj_arg values, b_lean_obj_arg no, b_lean_obj_arg io) {
    if (!lean_is_scalar(io)) { lean_inc(io); return io; }
    size_t i = lean_unbox(io), n = position(no), nv = lean_array_size(values);
    if (n > nv) n = nv;
    while (i < n) {
        unsigned tag = lean_obj_tag(lean_array_get_core(values, i));
        if (tag == JSON_ARR || tag == JSON_OBJ) break;
        i++;
    }
    return lean_box(i);
}

/* `JsonLib.Internal.pushRunC ascii isObject names values i j out` = `pushRun …` (`JsonLib/Internal/Runs.lean`): numbers in the
   usual form only; that of ECMAScript (`writeCanonical`) is written in Lean. */
LEAN_EXPORT lean_obj_res json_lib_push_run(uint8_t ascii, uint8_t isObject, b_lean_obj_arg names,
        b_lean_obj_arg values, b_lean_obj_arg io, b_lean_obj_arg jo, lean_obj_arg out) {
    size_t i = position(io), j = position(jo);
    if (i >= j) return out; /* nothing to write: `out` as it is, shared or not */
    size_t nv = lean_array_size(values), nn = lean_array_size(names);
    /* `p` is where the next byte goes and `limit` the end of the room (one byte kept for the NUL). The bytes from the end that
       `m_size` records to `p` are all ASCII; `SYNC` adds them to `m_size` and `m_length`, `LOAD` reads the string again. */
    lean_string_object * o;
    char * p, * limit;
#define LOAD() do { o = lean_to_string(out); p = o->m_data + o->m_size - 1; limit = o->m_data + o->m_capacity - 1; } while (0)
#define SYNC() do { size_t w_ = (size_t)(p - (o->m_data + o->m_size - 1)); o->m_size += w_; o->m_length += w_; *p = 0; } while (0)
    out = with_room(out, 80);
    LOAD();
    for (size_t k = i; k < j; k++) {
        if (isObject) {
            SYNC();
            if (k < nn) out = put_string(ascii, out, lean_array_get_core(names, k), k != 0);
            else out = put_raw(out, k != 0 ? ",\"\"" : "\"\"", k != 0 ? 3 : 2);
            out = with_room(out, 80);
            LOAD();
            *p++ = ':';
        }
        lean_object * v = k < nv ? lean_array_get_core(values, k) : lean_box(0);
        unsigned tag = lean_obj_tag(v);
        if (tag == JSON_STR) {
            SYNC();
            out = put_string(ascii, out, lean_ctor_get(v, 0), !isObject && k != 0);
            out = with_room(out, 80);
            LOAD();
            continue;
        }
        /* `p <= limit` (as in `push_string_core`), and at least 70 bytes of room here for `,` and a number by `put_number`, which
           writes at most 40 bytes (see there) */
        if (LEAN_UNLIKELY((size_t)(limit - p) < 70)) { SYNC(); out = with_room(out, 80); LOAD(); }
        if (!isObject && k != 0) *p++ = ',';
        switch (tag) {
        case JSON_NULL: __builtin_memcpy(p, "null", 4); p += 4; break;
        case JSON_BOOL:
            if (lean_ctor_get_uint8(v, 0)) { __builtin_memcpy(p, "true", 4); p += 4; }
            else { __builtin_memcpy(p, "false", 5); p += 5; }
            break;
        case JSON_NUMBER: {
            lean_object * c = lean_ctor_get(v, 0), * e = lean_ctor_get(v, 1);
            uint8_t neg = lean_ctor_get_uint8(v, JSON_NEG_OFFSET);
            /* `put_number` takes an exponent of at most 20 from `e >= 0`; the default `plainZeros` (5000) writes up to 5000 zeros
               in plain digits, which `pushParts` does */
            if (LEAN_LIKELY(lean_is_scalar(c) && lean_is_scalar(e) && lean_scalar_to_int64(e) <= 20)) {
                p = put_number(p, neg, (uint64_t)lean_unbox(c), (int64_t)lean_scalar_to_int64(e));
            } else {
                SYNC();
                lean_inc(c); lean_inc(e);
                out = json_lib_push_parts_lean(out, neg, c, e);
                out = with_room(out, 80);
                LOAD();
            }
            break;
        }
        default: break; /* arrays and objects: nothing, as `pushScalar` */
        }
        assert(p <= limit);
    }
    SYNC();
#undef LOAD
#undef SYNC
    return out;
}

/* ---- Numbers read as floats ---- */

/* `JsonLib.Internal.floatAtLean`, which is `floatAt` compiled from its definition in Lean: it decides where the routine does not. It
   takes `a` as its own. */
extern double json_lib_float_at_lean(lean_obj_arg a, size_t i, size_t e);

static double const exact_powers[23] = {1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
    1e17, 1e18, 1e19, 1e20, 1e21, 1e22};

/* The float nearest to `±w · 10^q`, for `w ≠ 0`; or NaN, which is no such float, where this does not decide. If `w` and the power of ten are
   exact as floats, one operation of the processor, which rounds correctly; otherwise the method of Eisel and Lemire (D. Lemire,
   "Number Parsing at a Gigabyte per Second", 2021) with the first 128 binary digits of the power, `powerOfTen128 (324 - q)`, from the
   tables in Lean `high = powersOfTenHigh` and `low = powersOfTenLow` (`JsonLib/OfFloat.lean`). It gives 0 near half-way between two
   floats, for powers beyond the tables (`q` above 324 or below -292), and for subnormal numbers and those beyond the largest float. */
static inline __attribute__((always_inline)) double float_of_word(b_lean_obj_arg high, b_lean_obj_arg low, int neg, uint64_t w,
                                                                 int64_t q) {
    if (w < (1ULL << 53) && q >= -22 && q <= 22) {
        double d = (double)w;
        d = q < 0 ? d / exact_powers[-q] : d * exact_powers[q];
        return neg ? -d : d;
    }
    /* The entry `K = 324 - q` of the tables, for `q` from 324 down to -292. `q` comes from a scalar `Int` (`float_of`, so
       |q| <= 2^31) or from at most 26 bytes with an exponent of at most six digits (`float_at`, so |q| < 10^6 + 26): `324 - q`
       does not wrap, and past the test `q` is within the tables, so `q * 1741647` is below 2^30. */
    if (q > 324 || 324 - q >= (int64_t)lean_array_size(high) || 324 - q >= (int64_t)lean_array_size(low)) return __builtin_nan("");
    {
        size_t K = (size_t)(324 - q);
        uint64_t th = lean_unbox_uint64(lean_array_get_core(high, K)), tl = lean_unbox_uint64(lean_array_get_core(low, K));
        /* ⌊q · log₂ 10⌋, as `powerOfTen128` computes it */
        int64_t l2 = q >= 0 ? (q * 1741647) >> 19 : -((((-q) * 1741647) >> 19) + 1);
        int lz = __builtin_clzll(w);
        uint64_t wn = w << lz;
        unsigned __int128 p1 = (unsigned __int128)wn * th, p2 = (unsigned __int128)wn * tl;
        uint64_t hi = (uint64_t)(p1 >> 64), mid = (uint64_t)p1, add = (uint64_t)(p2 >> 64);
        mid += add;
        hi += mid < add;
        /* The exact product differs from (hi, mid) by less than 2 units of `mid`: less than 1 from the digits of the power cut off,
           and less than 1 from the lowest word of the product, left out. */
        int u = (int)(hi >> 63);
        int shift = 9 + u;
        uint64_t m = hi >> shift; /* 53 binary digits and the one for rounding */
        uint64_t rest = hi & ((1ULL << shift) - 1);
        if ((m & 1) && rest == 0 && mid <= 2) return __builtin_nan("");
        if (!(m & 1) && rest == (1ULL << shift) - 1 && mid >= UINT64_MAX - 2) return __builtin_nan("");
        uint64_t mant = (m + 1) >> 1;
        int64_t be = 63 + u - lz + l2 + 1023;
        if (mant == (1ULL << 53)) { mant >>= 1; be++; }
        if (be <= 0 || be >= 2047) return __builtin_nan("");
        uint64_t bits = ((uint64_t)be << 52) | (mant & ((1ULL << 52) - 1)) | ((uint64_t)(neg != 0) << 63);
        double d;
        __builtin_memcpy(&d, &bits, 8);
        return d;
    }
}

/* `JsonLib.Internal.floatAtC high low a i e` = `floatAt a i e` (`JsonLib/Internal/Digits.lean`): the float nearest to the number
   from `i` to `e`, which the indexer has accepted. As yyjson reads numbers: the digits into one word; if it and the power of ten are
   exact as floats, one operation of the processor, which rounds correctly; otherwise the method of Eisel and Lemire (D. Lemire,
   "Number Parsing at a Gigabyte per Second", 2021) with the first 128 binary digits of the power, `powerOfTen128 (324 - q)`, from the
   tables in Lean `high = powersOfTenHigh` and `low = powersOfTenLow` (`JsonLib/OfFloat.lean`). Where these do not decide (near
   half-way between two floats), and for more than 19 digits or 26 bytes, exponents of more than six digits, powers beyond the tables
   (`q` above 324 or below -292), subnormal numbers and those beyond the largest float, `floatAt` itself. */
LEAN_EXPORT double json_lib_float_at(b_lean_obj_arg high, b_lean_obj_arg low, b_lean_obj_arg a, size_t i, size_t e) {
    size_t size = lean_sarray_size(a);
    /* More than 26 bytes: likely more than 19 digits, which only the definition in Lean reads; giving up at once saves reading 19. */
    if (e > size || i >= e || e - i > 26) goto slow;
    uint8_t const * p = lean_sarray_cptr(a) + i;
    uint8_t const * end = lean_sarray_cptr(a) + e;
    int neg = *p == '-';
    p += neg;
    uint64_t w = 0;
    int digits = 0;
    int64_t q = 0;
    while (p < end && *p == '0') p++;
    for (; p < end && (unsigned)(*p - '0') < 10; p++) {
        if (digits == 19) goto slow;
        w = 10 * w + (uint64_t)(*p - '0');
        digits++;
    }
    if (p < end && *p == '.') {
        p++;
        if (digits == 0) for (; p < end && *p == '0'; p++) q--;
        for (; p < end && (unsigned)(*p - '0') < 10; p++) {
            if (digits == 19) goto slow;
            w = 10 * w + (uint64_t)(*p - '0');
            digits++;
            q--;
        }
    }
    if (p < end && (*p | 0x20) == 'e') {
        p++;
        int minus = 0;
        if (p < end && (*p == '-' || *p == '+')) { minus = *p == '-'; p++; }
        int64_t x = 0;
        int k = 0;
        for (; p < end && (unsigned)(*p - '0') < 10; p++) {
            if (++k > 6) goto slow;
            x = 10 * x + (*p - '0');
        }
        q += minus ? -x : x;
    }
    if (p != end) goto slow;
    /* Zero, also written -0, 0.0 or 0e5: `number` gives `JsonNumber.zero`, which is not negative, so +0.0. */
    if (w == 0) return 0.0;
    double d = float_of_word(high, low, neg, w, q);
    if (d == d) return d;
slow:
    lean_inc(a);
    return json_lib_float_at_lean(a, i, e);
}

/* `JsonLib.Internal.floatOfLean`, which is `floatOf` compiled from its definition in Lean: it decides where the routine does not. It
   takes `c` and `x` as its own. */
extern double json_lib_float_of_lean(uint8_t neg, lean_obj_arg c, lean_obj_arg x);

/* `JsonLib.Internal.JsonNumber.floatOfC high low neg c x` = `floatOf neg c x` (`JsonLib/Number.lean`): the float nearest to
   `±c · 10^x`, by `float_of_word` where `c` is a small natural number (below 2^63), not 0, and `x` a small integer. Elsewhere, and
   where `float_of_word` does not decide, `floatOf` itself. */
LEAN_EXPORT double json_lib_float_of(b_lean_obj_arg high, b_lean_obj_arg low, uint8_t neg, b_lean_obj_arg c, b_lean_obj_arg x) {
    if (lean_is_scalar(c) && lean_is_scalar(x)) {
        uint64_t w = (uint64_t)lean_unbox(c);
        int64_t q = lean_scalar_to_int64(x);
        if (w != 0) {
            double d = float_of_word(high, low, neg, w, q);
            if (d == d) return d;
        }
    }
    lean_inc(c);
    lean_inc(x);
    return json_lib_float_of_lean(neg, c, x);
}

/* ---- Ends of strings ---- */



#define ALWAYS static inline __attribute__((always_inline))

/* For each byte: 1 if it follows `\` in a two-character escape (`"`, `\`, `/`, `b`, `f`, `n`, `r`, `t`), 2 for `u`; 4 if it is a
   hexadecimal digit. A table, as tests one after the other are branches that the processor guesses wrongly for random digits. */
static uint8_t const byte_class[256] = {
    ['"'] = 1, ['\\'] = 1, ['/'] = 1, ['b'] = 1 | 4, ['f'] = 1 | 4, ['n'] = 1, ['r'] = 1, ['t'] = 1, ['u'] = 2,
    ['0'] = 4, ['1'] = 4, ['2'] = 4, ['3'] = 4, ['4'] = 4, ['5'] = 4, ['6'] = 4, ['7'] = 4, ['8'] = 4, ['9'] = 4,
    ['a'] = 4, ['c'] = 4, ['d'] = 4, ['e'] = 4, ['A'] = 4, ['B'] = 4, ['C'] = 4, ['D'] = 4, ['E'] = 4, ['F'] = 4,
};

/* After `\` at `p`: the position after the escape, or 0 (`escapeEnd`, `JsonLib/Internal/Index.lean`). */
ALWAYS size_t escape_end(uint8_t const * d, size_t n, size_t p) {
    if (p + 1 >= n) return 0;
    uint8_t c = byte_class[d[p + 1]];
    if (c & 1) return p + 2;
    if (!(c & 2) || p + 5 >= n) return 0;
    if (byte_class[d[p + 2]] & byte_class[d[p + 3]] & byte_class[d[p + 4]] & byte_class[d[p + 5]] & 4) return p + 6;
    return 0;
}

/* After the first byte `b` (from 0x80 on) of a character at `p`: the position after it, or 0 (`utf8End`). As `utf8EndFast` in Lean:
   the most common first bytes tested first, without a loop. */
ALWAYS size_t char_end(uint8_t const * d, size_t n, size_t p, uint8_t b) {
    size_t i = p + 1;
    if ((uint8_t)(b - 0xC2) < 0x1E) return i < n && (uint8_t)(d[i] ^ 0x80) < 0x40 ? i + 1 : 0;
    if ((uint8_t)(b - 0xE1) < 0x0F && b != 0xED)
        return n - i >= 2 && (uint8_t)((d[i] ^ 0x80) | (d[i + 1] ^ 0x80)) < 0x40 ? i + 2 : 0;
    size_t m; /* the bytes after the second */
    uint8_t lo, hi; /* the bounds of the second */
    if ((uint8_t)(b - 0xE0) < 0x10) { m = 1; lo = b == 0xE0 ? 0xA0 : 0x80; hi = b == 0xED ? 0x9F : 0xBF; }
    else if ((uint8_t)(b - 0xF0) < 5) { m = 2; lo = b == 0xF0 ? 0x90 : 0x80; hi = b == 0xF4 ? 0x8F : 0xBF; }
    else return 0;
    if (n - i <= m || d[i] < lo || d[i] > hi || (uint8_t)(d[i + 1] ^ 0x80) >= 0x40) return 0;
    if (m == 2 && (uint8_t)(d[i + 2] ^ 0x80) >= 0x40) return 0;
    return i + m + 1;
}

/* Marks of 16 bytes in plain C: bit `i` is 1 for byte `i` if `f` of it is 1, in the form of `marks` in Lean
   (`JsonLib/Internal/Marks.lean`), which the C compiler makes into a few vector instructions where the processor has them (SSE2 on
   x86-64, Neon on 64-bit ARM), as it does for the code in Lean. Words of eight bytes with operations on bits in place of that made
   long strings 4 times as slow as the code in Lean. */
#define MARKS16(p, f) ({ \
        uint8_t const * q_ = (p); \
        unsigned m_ = 0; \
        for (int i_ = 0; i_ < 16; i_++) m_ |= (unsigned)f(q_[i_]) << i_; \
        m_; })

ALWAYS unsigned not_plain_bit(uint8_t b) { return (b == '"') | (b == '\\') | ((uint8_t)(b + 0x80) < 0xA0); }
ALWAYS unsigned not_ws_bit(uint8_t b) { return ((b == ' ') | (b == '\n') | ((b & 0xFB) == 0x09)) ^ 1; }
ALWAYS unsigned not_digit_bit(uint8_t b) { return (uint8_t)(b - '0') > 9; }

/* Keeps the compiler from computing the position of a byte found before it knows that one is found: on the way to the next block
   it would wait for the mask of each block, which made long strings 6 times as slow at level 1. */
#define HIDE(m) __asm__("" : "+r"(m))

ALWAYS int is_special(uint8_t b) { return b < 0x20 || b >= 0x80 || b == '"' || b == '\\'; }

/* The end of a string from `k < n`: `2 * (j + 1) + esc'` for the closing quotation mark at `j`, or 0. As `stringEnd` is compiled in
   Lean (`plainEnd`): the first four bytes of a run tested alone, as most runs between two special bytes are short (in text that is
   not ASCII, a run is often the bytes between two characters), then 16 bytes at a time (`MARKS16`). The same at levels 0 and 1:
   on x86-64 the compiler makes SSE2 of the marks, and a loop written with SSE2 was a few per cent slower. A block right after each
   character, or a run looked at byte by byte, made strings of text up to 2.5 times and plain strings up to 10 times as slow as the
   code in Lean. */
ALWAYS size_t string_end_scan(uint8_t const * d, size_t n, size_t k, size_t esc, int lv) {
    (void)lv;
    for (;;) {
        if (k >= n) return 0;
        if (is_special(d[k])) goto found;
        if (++k >= n) return 0;
        if (is_special(d[k])) goto found;
        if (++k >= n) return 0;
        if (is_special(d[k])) goto found;
        if (++k >= n) return 0;
        if (is_special(d[k])) goto found;
        k++;
        while (n - k >= 16) {
            unsigned m = MARKS16(d + k, not_plain_bit);
            if (m) { HIDE(m); k += (size_t)__builtin_ctz(m); goto found; }
            k += 16;
        }
        while (k < n) {
            if (is_special(d[k])) goto found;
            k++;
        }
        return 0;
    found: {
            uint8_t b = d[k];
            if (b == '"') return 2 * (k + 1) + esc;
            if (b == '\\') { k = escape_end(d, n, k); if (!k) return 0; esc = 1; continue; }
            if (b < 0x20) return 0;
            k = char_end(d, n, k, b);
            if (!k) return 0;
        }
    }
}

#if JSON_LIB_X86
/* The last bytes from `k`, fewer than 32, followed by zeros: a control byte, which ends a string as the end of the text does. */
__attribute__((target("avx2"), noinline)) static u32v load_tail(uint8_t const * d, size_t n, size_t k) {
    uint8_t tail[32] = {0};
    __builtin_memcpy(tail, d + k, n - k);
    u32v v;
    __builtin_memcpy(&v, tail, 32);
    return v;
}

AVX2 unsigned specials(u32v v) { return mask((u32v)((v == splat('"')) | (v == splat('\\')) | (v <= splat(0x1F)))); }

/* `string_end_scan` 32 bytes at a time, UTF-8 included (`utf8_errors`). */
__attribute__((target("avx2"), noinline)) static size_t string_end_avx2_rest(uint8_t const * d, size_t n, size_t k, size_t esc) {
    u32v prev = {0}; /* the byte before `k` is ASCII: a quotation mark or the end of an escape */
    unsigned prev_high = 0;
    u32v errors = {0};
    u32v const index = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
                        29, 30, 31};
    for (;;) {
        if (k >= n) return 0;
        u32v v;
        if (n - k >= 32) __builtin_memcpy(&v, d + k, 32);
        else v = load_tail(d, n, k);
        unsigned s = specials(v);
        unsigned high = mask(v);
        if (s == 0) {
            if (high | prev_high) errors |= utf8_errors(v, prev);
            prev = v;
            prev_high = high;
            k += 32;
            continue;
        }
        unsigned z = (unsigned)__builtin_ctz(s);
        if ((high & ((1u << z) - 1)) | prev_high) {
            /* the bytes from the one found on as spaces, so that a character cut there is an error */
            u32v after = (u32v)(index >= splat((unsigned char)z));
            errors |= utf8_errors((v & ~after) | (splat(' ') & after), prev);
        }
        if (mask((u32v)(errors != 0))) return 0;
        k += z;
        if (k >= n) return 0;
        uint8_t b = d[k];
        for (;;) {
            if (b == '"') return 2 * (k + 1) + esc;
            if (b != '\\') return 0;
            k = escape_end(d, n, k);
            if (!k) return 0;
            esc = 1;
            /* escapes often follow each other, or the string ends after one: those are seen without a block */
            if (k >= n) return 0;
            b = d[k];
            if (b != '\\' && b != '"') break;
        }
        prev = (u32v){0};
        prev_high = 0;
    }
}

/* Most strings end in their first 32 bytes, with only plain bytes before: that is seen here, the rest in the function above. */
__attribute__((target("avx2"))) static inline size_t string_end_avx2(uint8_t const * d, size_t n, size_t k, size_t esc) {
    if (n - k >= 32) {
        u32v v;
        __builtin_memcpy(&v, d + k, 32);
        unsigned s = specials(v);
        unsigned high = mask(v);
        if (s) {
            unsigned z = (unsigned)__builtin_ctz(s);
            if (!(high & ((1u << z) - 1)) && d[k + z] == '"') return 2 * (k + z + 1) + esc;
        }
    }
    return string_end_avx2_rest(d, n, k, esc);
}

__attribute__((target("avx2"), noinline)) static size_t string_end_level2(uint8_t const * d, size_t n, size_t k, size_t esc) {
    return string_end_avx2(d, n, k, esc);
}
#endif

static size_t string_end_level1(uint8_t const * d, size_t n, size_t k, size_t esc) { return string_end_scan(d, n, k, esc, 1); }
static size_t string_end_level0(uint8_t const * d, size_t n, size_t k, size_t esc) { return string_end_scan(d, n, k, esc, 0); }

/* `JsonLib.Internal.stringEndC a i esc` = `stringEnd a i esc` (`JsonLib/Internal/Index.lean`): inside a string from `i`, the second
   number of its entry, `2 * (j + 1) + esc'` for the closing quotation mark at `j`, where `esc'` says whether there was an escape
   (`esc` or one from `i` on), or 0 if the string is not right before it or the text ends. Lean calls it after the first 16 bytes
   (`stringEndWithC`), so it is not made for short strings. */
static inline lean_obj_res string_end(b_lean_obj_arg a, size_t i, uint8_t esc, int lv) {
    size_t n = lean_sarray_size(a);
    if (i >= n) return lean_box(0);
    uint8_t const * d = lean_sarray_cptr(a);
    size_t r;
#if JSON_LIB_X86
    if (lv >= 2) r = string_end_level2(d, n, i, esc);
    else
#endif
    if (lv == 1) r = string_end_level1(d, n, i, esc);
    else r = string_end_level0(d, n, i, esc);
    /* `r` is 0 or `2 * (j + 1) + esc` with `j < n` < 2^63: no wrap in `size_t`; `lean_usize_to_nat` boxes it if it is below
       2^63, as it is for texts below 2^62 bytes, and makes a large `Nat` otherwise */
    return lean_usize_to_nat(r);
}

LEAN_EXPORT lean_obj_res json_lib_string_end(b_lean_obj_arg a, size_t i, uint8_t esc) { return string_end(a, i, esc, level()); }

/* ---- The index ----

   `indexText` (`JsonLib/Internal/Index.lean`) token after token, as `go` goes there, with the ends of strings, whitespace and digits
   found 32 or 16 bytes at a time; the entries are kept in a buffer of words, on the stack for small texts, and copied to an array at
   the end. Where a token is not right, or its entry would not fit in a word as `go` packs it, `go` takes over from the point before
   it (`indexFrom`), with the entries and the open arrays and objects up to there: it decides those cases. (Calling `indexText`
   from the start there made a text cut short after many numbers, or a string of more than 2^21 bytes, 1.5 times as slow as Lean.) (An index in two stages as simdjson makes it was tried and set aside: see
   `docs/proposals/performance.md`.) */

LEAN_EXPORT lean_object * lp_JsonLib_JsonLib_Internal_indexText(b_lean_obj_arg a);
/* `JsonLib.Internal.indexFrom`: `go` from a point between two tokens, as `indexText` ends. It takes its arguments as its own. */
LEAN_EXPORT lean_object * json_lib_index_from(lean_obj_arg a, uint8_t mode, size_t i, lean_obj_arg t, lean_obj_arg st);
/* `JsonLib.Internal.stringEntryOf`: the entry of a string, as `go` packs it, also where it does not fit in a word. */
LEAN_EXPORT lean_object * json_lib_string_entry(size_t j, size_t e, size_t v);
void * realloc(void *, size_t);
void free(void *);

/* Words in a buffer that starts as `own` (on the machine stack) and moves to the heap when it is full. */
typedef struct { uint64_t * p; size_t n, cap; uint64_t * own; } words;

/* Where `go` takes over from the routine: at `k`, in the mode `mode`, with the first `n` entries of the buffer, then the entry of
   the string from `j` to `v / 2` if `v` is not 0, and the open arrays and objects `stack` (a `Stack`). */
typedef struct { size_t k, n, j, v; uint8_t mode; lean_object * stack; } resume;

/* The `n` words of the buffer `p` of `cap` words, in one of `2 * cap` on the heap, or 0 if there is no memory (then `p` is kept). */
static uint64_t * grow(uint64_t * p, size_t n, size_t cap, uint64_t const * own) {
    /* `cap` starts at the larger of 256 and `n / 8 + 64` (entries) or at 64 (open arrays and objects), and doubles only when
       full; so it is at most twice the larger of that start and the number of entries, each at least one byte of a text below
       2^38 bytes: below 2^40, and `2 * cap * 8` does not wrap; tested anyway, as no memory (Lean decides) */
    if (cap > SIZE_MAX / (2 * sizeof(uint64_t))) return 0;
    if (p != own) return (uint64_t *)realloc(p, 2 * cap * sizeof(uint64_t));
    uint64_t * q = (uint64_t *)malloc(2 * cap * sizeof(uint64_t));
    if (q) __builtin_memcpy(q, p, n * sizeof(uint64_t));
    return q;
}

/* `x` after the `n` words of the buffer `p` of `cap` words: the buffers are kept in local variables, which the compiler can keep in
   registers; through a pointer it would read them again after each word written. Without memory for more, to `done` (or `failed`). */
#define PUSH(p, n, cap, own, x) PUSH_OR(p, n, cap, own, x, done)
#define PUSH_OR(p, n, cap, own, x, failed) do { \
        if (LEAN_UNLIKELY((n) == (cap))) { \
            uint64_t * q_ = grow(p, n, cap, own); \
            if (!q_) goto failed; \
            (p) = q_; \
            (cap) *= 2; \
        } \
        (p)[(n)++] = (x); \
    } while (0)

ALWAYS int is_ws(uint8_t b) { return b == ' ' || b == '\n' || b == '\r' || b == '\t'; }
ALWAYS int is_digit(uint8_t b) { return (uint8_t)(b - '0') <= 9; }
/* Whether a number may begin with `b`: `-` or a digit, in one test of a bit (bit 0 for `-`, 3 to 12 for the digits), so that the
   compiler makes no branch on `-` alone, which the processor guesses wrongly for numbers with and without sign in turn. */
ALWAYS int starts_number(uint8_t b) {
    unsigned t = (uint8_t)(b - '-');
    return (t < 13) & (0x1FF9u >> (t & 15));
}

#if JSON_LIB_X86
static inline size_t skip_ws16(uint8_t const * d, size_t n, size_t k) {
    for (; n - k >= 16; k += 16) {
        u16v v;
        __builtin_memcpy(&v, d + k, 16);
        unsigned m = ~mask16((v == splat16(' ')) | (v == splat16('\n')) | (v == splat16('\r')) | (v == splat16('\t'))) & 0xFFFF;
        if (m) { HIDE(m); return k + (size_t)__builtin_ctz(m); }
    }
    return k;
}

__attribute__((target("avx2"))) static inline size_t skip_ws32(uint8_t const * d, size_t n, size_t k) {
    for (; n - k >= 32; k += 32) {
        u32v v;
        __builtin_memcpy(&v, d + k, 32);
        unsigned m = ~mask((u32v)((v == splat(' ')) | (v == splat('\n')) | (v == splat('\r')) | (v == splat('\t'))));
        if (m) { HIDE(m); return k + (size_t)__builtin_ctz(m); }
    }
    return k;
}
#endif


/* Whether the 16 bytes at `d` are all whitespace. */
ALWAYS int all_ws16(uint8_t const * d, int lv) {
    (void)lv;
#if JSON_LIB_X86
    if (lv >= 1) {
        u16v v;
        __builtin_memcpy(&v, d, 16);
        return mask16((v == splat16(' ')) | (v == splat16('\n')) | (v == splat16('\r')) | (v == splat16('\t'))) == 0xFFFF;
    }
#endif
    return MARKS16(d, not_ws_bit) == 0;
}

/* The first byte from `k` that is not whitespace. The first four are tested alone, as `skipWs` is compiled in Lean: many runs are
   empty, one byte long, or a line break and a few bytes of indentation. A run that goes on is mostly indentation, of the same
   length again and again: up to 16 bytes more are looked at one by one, whose end the processor guesses, and whether all 16 are
   whitespace is one test that only chooses the way. Only runs longer than that are found in blocks. A block where a loop of bytes
   would do puts its time on the chain from token to token: four bytes alone and then a block made runs of 4 to 12 bytes before
   short numbers 1.11 to 1.14 times as slow as in Lean, bytes alone up to 16 and then a block made runs of 21 to 60 bytes 1.4 times
   as slow. A block loop that finds the byte returns it at once (a byte found near the end, with fewer bytes left than its block, is
   found again by the next loop): one block more on the way would lengthen the chain, which made indented numbers 1.3 times as
   slow. */
ALWAYS size_t skip_ws(uint8_t const * d, size_t n, size_t k, int lv) {
    if (k >= n || !is_ws(d[k])) return k;
    k++;
    if (k >= n || !is_ws(d[k])) return k;
    k++;
    if (k >= n || !is_ws(d[k])) return k;
    k++;
    if (k >= n || !is_ws(d[k])) return k;
    k++;
    if (n - k >= 16) {
        if (!all_ws16(d + k, lv)) {
            while (is_ws(d[k])) k++;
            return k;
        }
        k += 16;
    }
#if JSON_LIB_X86
    if (lv >= 2) {
        k = skip_ws32(d, n, k);
        if (n - k >= 32) return k;
    }
    if (lv >= 1) {
        k = skip_ws16(d, n, k);
        if (n - k >= 16) return k;
    }
#endif
    for (; n - k >= 16; k += 16) {
        unsigned m = MARKS16(d + k, not_ws_bit);
        if (m) { HIDE(m); return k + (size_t)__builtin_ctz(m); }
    }
    while (k < n && is_ws(d[k])) k++;
    return k;
}

/* The first byte from `k` that is not a digit. As `digitsEnd` is compiled in Lean: 16 bytes at once from the first, with no byte
   tested alone, so that the time does not depend on how many digits there are, and no branch is guessed wrongly where numbers of
   different lengths follow each other (two bytes tested alone before the block made integers 1.4 to 1.8 times as slow as Lean). */
ALWAYS size_t digits_end(uint8_t const * d, size_t n, size_t k, int lv) {
    (void)lv;
    /* no `HIDE` here: a second block is rare, and the empty statement made integers 6 to 9 % slower */
#if JSON_LIB_X86
    if (lv >= 1) {
        for (; n - k >= 16; k += 16) {
            u16v v;
            __builtin_memcpy(&v, d + k, 16);
            unsigned m = mask16((u16v)(v - splat16('0')) > splat16(9));
            if (m) return k + (size_t)__builtin_ctz(m);
        }
    } else
#endif
        for (; n - k >= 16; k += 16) {
            unsigned m = MARKS16(d + k, not_digit_bit);
            if (m) return k + (size_t)__builtin_ctz(m);
        }
    while (k < n && is_digit(d[k])) k++;
    return k;
}

/* After a number from `j`, whose first byte `c` is `-` or a digit: its end, or 0 where the number is not right or `go` has to
   decide (`numberEnd`). The digits after the first byte are found first, from `j + 1`, whatever `c` is; the rules for `-` and `0`
   are then checked with operations on bits, and one branch that is never taken where the text is JSON. So the end of the digits
   depends on `j` only, not on the byte read there: with a branch on `-`, which the processor guesses wrongly for numbers with and
   without sign in turn, or `j + (c == '-')`, which made each number wait for the byte, numbers took up to 1.7 ns longer each. A
   `0` followed by digits is left to `go` (which stops after the `0`). */
ALWAYS size_t number_end(uint8_t const * d, size_t n, size_t j, uint8_t c, int lv) {
    size_t k = digits_end(d, n, j + 1, lv);
    uint8_t c1 = j + 1 < n ? d[j + 1] : 0;
    int minus = c == '-', zero = c == '0';
    if ((minus & ((k == j + 1) | ((c1 == '0') & (k != j + 2)))) | (zero & (k != j + 1))) return 0;
    if (k >= n) return k;
    uint8_t x = d[k];
    /* most numbers have neither a fraction nor an exponent: one test */
    if (LEAN_LIKELY((x != '.') & ((x | 0x20) != 'e'))) return k;
    if (x == '.') {
        size_t s = k + 1;
        k = digits_end(d, n, s, lv);
        if (k == s) return 0;
    }
    if (k < n && (d[k] | 0x20) == 'e') {
        k++;
        if (k < n && (d[k] == '+' || d[k] == '-')) k++;
        size_t s = k;
        k = digits_end(d, n, s, lv);
        if (k == s) return 0;
    }
    return k;
}

/* Bounds of the packing of entries by `go`: positions below 2^38, lengths of strings below 2^21, of scalars and containers (in
   entries) below 2^22. */
#define POSITIONS ((uint64_t)1 << 38)
#define STRINGS ((size_t)1 << 21)
#define SCALARS ((size_t)1 << 22)

/* The entries of the text, as `go` makes them, in `out`; or 0 where the definition in Lean has to decide. */
ALWAYS int entries(uint8_t const * d, size_t n, words * out, resume * r, int lv) {
    enum { VALUE, AFTER, NAME } mode = VALUE;
    /* the entry of each open array or object, times 2, + 1 for objects */
    uint64_t own[64];
    uint64_t * sp = own;
    size_t depth = 0, scap = 64;
    uint64_t * ep = out->p;
    size_t en = out->n, ecap = out->cap;
    int ok = 0;
    size_t k = 0;
    /* Where a token is not right or its entry does not fit, `go` takes over from `k` in the mode `mode`, before the token, with
       the first `en` entries: an entry already pushed for the token is taken back. Nothing more is kept for that on the way, as
       more variables in the loop made integers 6 % slower. */
    for (;;) {
        size_t j = skip_ws(d, n, k, lv);
        if (j >= n) break;
        uint8_t c = d[j];
        if (mode == VALUE || mode == NAME) {
            if (c == '"') {
                size_t v;
#if JSON_LIB_X86
                if (lv >= 2) v = string_end_avx2(d, n, j + 1, 0);
                else
#endif
                v = j + 1 < n ? string_end_scan(d, n, j + 1, 0, lv) : 0;
                if (!v) goto done;
                size_t e = v / 2;
                if (LEAN_UNLIKELY(e - j >= STRINGS)) {
                    /* `go` goes on after the string, with its entry made in Lean (`stringEntryOf`): a long string is not
                       scanned again */
                    size_t q = e;
                    if (mode == NAME) {
                        q = skip_ws(d, n, e, lv);
                        if (q >= n || d[q] != ':') goto done;
                        q++;
                    }
                    r->v = v;
                    r->j = j;
                    k = q;
                    mode = mode == NAME ? VALUE : AFTER;
                    goto done;
                }
                PUSH(ep, en, ecap, out->own, (8 * j + 1) + ((uint64_t)(2 * (e - j) + (v & 1)) << 41));
                if (mode == NAME) {
                    size_t q = skip_ws(d, n, e, lv);
                    if (q >= n || d[q] != ':') { en--; goto done; }
                    k = q + 1;
                    mode = VALUE;
                } else { k = e; mode = AFTER; }
                continue;
            }
            if (mode == NAME) goto done;
            if (c == '[' || c == '{') {
                size_t o = en;
                PUSH(ep, en, ecap, out->own, 8 * j + (c == '[' ? 2 : 3));
                size_t q = skip_ws(d, n, j + 1, lv);
                if (q >= n) { en--; goto done; }
                if (d[q] == (c == '[' ? ']' : '}')) {
                    ep[o] += (uint64_t)1 << 41;
                    k = q + 1;
                    mode = AFTER;
                    continue;
                }
                PUSH_OR(sp, depth, scap, own, 2 * o + (c == '{'), open_failed);
                k = q;
                mode = c == '[' ? VALUE : NAME;
                continue;
            }
            size_t e, kind;
            if (starts_number(c)) { e = number_end(d, n, j, c, lv); kind = 0; }
            else if (c == 'n') { e = (n - j >= 4 && d[j + 1] == 'u' && d[j + 2] == 'l' && d[j + 3] == 'l') ? j + 4 : 0; kind = 4; }
            else if (c == 't') { e = (n - j >= 4 && d[j + 1] == 'r' && d[j + 2] == 'u' && d[j + 3] == 'e') ? j + 4 : 0; kind = 5; }
            else if (c == 'f') {
                e = (n - j >= 5 && d[j + 1] == 'a' && d[j + 2] == 'l' && d[j + 3] == 's' && d[j + 4] == 'e') ? j + 5 : 0;
                kind = 6;
            } else goto done;
            if (!e || e - j >= SCALARS) goto done;
            PUSH(ep, en, ecap, out->own, (8 * j + kind) + ((uint64_t)(e - j) << 41));
            k = e;
            mode = AFTER;
            if (kind == 0 && depth && !(sp[depth - 1] & 1))
                /* Numbers one after the other in an array, in a loop of their own: few instructions for each, so that the time
                   is that of finding where each ends. Anything else is left to the loop above, from the last number. */
                for (;;) {
                    size_t q = k;
                    if (q >= n) break;
                    if (d[q] != ',') {
                        q = skip_ws(d, n, q, lv);
                        if (q >= n || d[q] != ',') break;
                    }
                    size_t s = q + 1;
                    if (s >= n) break;
                    uint8_t b = d[s];
                    if (!starts_number(b)) {
                        s = skip_ws(d, n, s, lv);
                        if (s >= n) break;
                        b = d[s];
                        if (!starts_number(b)) break;
                    }
                    size_t f = number_end(d, n, s, b, lv);
                    if (!f || f - s >= SCALARS) goto done;
                    PUSH(ep, en, ecap, out->own, 8 * s + ((uint64_t)(f - s) << 41));
                    k = f;
                }
            continue;
        }
        /* after a value: a comma or the end of the innermost array or object */
        if (depth == 0) goto done;
        uint64_t top = sp[depth - 1];
        int object = top & 1;
        if (c == ',') { k = j + 1; mode = object ? NAME : VALUE; continue; }
        if (c == (object ? '}' : ']')) {
            size_t o = (size_t)(top / 2);
            size_t rest = en - o;
            if (rest >= SCALARS) goto done;
            ep[o] += (uint64_t)rest << 41;
            depth--;
            k = j + 1;
            mode = AFTER;
            continue;
        }
        goto done;
    }
    ok = mode == AFTER && depth == 0;
    goto done;
open_failed:
    en--;
done:
    if (!ok) {
        r->k = k;
        r->n = en;
        r->mode = (uint8_t)mode;
        lean_object * st = lean_box(0);
        for (size_t i = 0; i < depth; i++) {
            /* `Stack.array` or `Stack.object`, the innermost first */
            /* tag 1 or 2 (`Stack.array`, `Stack.object`); `sp[i] / 2` is an entry number, below 2^38, so a scalar */
            lean_object * c = lean_alloc_ctor(1 + (unsigned)(sp[i] & 1), 2, 0);
            lean_ctor_set(c, 0, lean_box(sp[i] / 2));
            lean_ctor_set(c, 1, st);
            st = c;
        }
        r->stack = st;
    }
    if (sp != own) free(sp);
    out->p = ep;
    out->n = en;
    out->cap = ecap;
    return ok;
}

#if JSON_LIB_X86
__attribute__((target("avx2"), noinline)) static int entries_level2(uint8_t const * d, size_t n, words * out, resume * r) {
    return entries(d, n, out, r, 2);
}
#endif
__attribute__((noinline)) static int entries_level1(uint8_t const * d, size_t n, words * out, resume * r) { return entries(d, n, out, r, 1); }
__attribute__((noinline)) static int entries_level0(uint8_t const * d, size_t n, words * out, resume * r) { return entries(d, n, out, r, 0); }

/* `JsonLib.Internal.indexTextC a` = `indexText a` (`JsonLib/Internal/Index.lean`). */
static lean_obj_res index_text(b_lean_obj_arg a, int lv) {
    size_t n = lean_sarray_size(a);
    uint8_t const * d = lean_sarray_cptr(a);
    /* every position below 2^38, as `go` needs it to pack an entry: tested once here, as a test for each token cost 10 % */
    if (n >= POSITIONS) return lp_JsonLib_JsonLib_Internal_indexText(a);
    /* about one entry for each 8 bytes in common documents; the buffer grows if there are more */
    uint64_t own[256];
    words es = {own, 0, 256, own};
    /* n < 2^38, so `es.cap * 8` < 2^36 + 512 */
    if (n / 8 + 64 > es.cap) {
        es.cap = n / 8 + 64;
        es.p = (uint64_t *)malloc(es.cap * sizeof(uint64_t));
        if (!es.p) return lp_JsonLib_JsonLib_Internal_indexText(a);
    }
    int ok;
    resume rs;
    rs.v = 0;
#if JSON_LIB_X86
    if (lv >= 2) ok = entries_level2(d, n, &es, &rs);
    else
#endif
    if (lv == 1) ok = entries_level1(d, n, &es, &rs);
    else ok = entries_level0(d, n, &es, &rs);
    size_t m = ok ? es.n : rs.n, big = !ok && rs.v;
    /* `rs.k <= n`: every value of `k` in `entries` is a position in the text or its end; so `n - rs.k` does not wrap, and the
       capacity is at most `m + 1 + n + 2` < 2^39 entries, which `lean_alloc_array` multiplies by 8 with a checked product */
    assert(ok || rs.k <= n);
    /* `go` may push more entries: room for them, as `reserved` gives it (one for every byte left in a text of 1 MB or more) */
    lean_object * t = lean_alloc_array(m + big, ok ? m : m + big + (n >= 1048576 ? n - rs.k + 2 : (n - rs.k) / 8 + 1));
    lean_object ** p = lean_array_cptr(t);
    /* each entry is below 2^63 (position below 2^41 plus a length below 2^22 shifted by 41), so it is a scalar `Nat` */
    for (size_t k = 0; k < m; k++) { assert(es.p[k] >> 63 == 0); p[k] = lean_box(es.p[k]); }
    if (big) p[m] = json_lib_string_entry(rs.j, rs.v / 2, rs.v);
    if (es.p != es.own) free(es.p);
    if (!ok) {
        lean_inc(a);
        return json_lib_index_from(a, rs.mode, rs.k, t, rs.stack);
    }
    lean_object * r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, t);
    return r;
}

LEAN_EXPORT lean_obj_res json_lib_index_text(b_lean_obj_arg a) { return index_text(a, level()); }

/* ---- For the tests (`Routines.lean`): the routines at a level chosen, at most the one found ---- */

LEAN_EXPORT uint8_t json_lib_vector_level(lean_obj_arg unit) {
    (void)unit;
    return (uint8_t)level();
}

LEAN_EXPORT lean_obj_res json_lib_index_text_at(uint8_t want, b_lean_obj_arg a) { return index_text(a, at_most(want)); }

LEAN_EXPORT lean_obj_res json_lib_string_end_at(uint8_t want, b_lean_obj_arg a, size_t i, uint8_t esc) {
    return string_end(a, i, esc, at_most(want));
}

LEAN_EXPORT lean_obj_res json_lib_of_bytes_at(uint8_t want, b_lean_obj_arg b) { return of_bytes(b, at_most(want)); }
