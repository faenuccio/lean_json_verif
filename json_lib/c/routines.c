/* The routines in C of JsonLib. Each one is `@[extern]` on a definition in Lean, which is its meaning and what the proofs see, and
   must give what that definition gives for every input: the comment above each names it. `Routines.lean` compares the two
   (`lake test`). `lake build -K pure=true` builds the library without this file. The style is that of the C of Lean core for
   `ByteArray.copySlice` (`lean_byte_array_copy_slice`): borrowed arguments, `size_t` for `USize`, objects only through `lean.h`. */
#include <lean/lean.h>

/* ---- Strings from bytes ---- */

/* The `n` bytes at `d`, which are UTF-8, as a new string: one allocation and one copy. Its length counts the characters, that is the
   bytes that are not 10xxxxxx; for ASCII, which the first loop recognises many bytes at a time, it is `n`. */
static lean_obj_res make_string(uint8_t const * d, size_t n) {
    uint8_t any = 0;
    for (size_t k = 0; k < n; k++) any |= d[k];
    size_t length = n;
    if (any & 0x80) {
        length = 0;
        for (size_t k = 0; k < n; k++) length += (d[k] & 0xC0) != 0x80;
    }
    lean_object * r = lean_alloc_string(n + 1, n + 1, length);
    __builtin_memcpy(lean_to_string(r)->m_data, d, n);
    lean_to_string(r)->m_data[n] = 0;
    return r;
}

/* Whether the `n` bytes at `d` are UTF-8, as `ByteArray.validateUTF8` decides (RFC 3629: shortest forms only, no surrogates,
   nothing above U+10FFFF). Sixteen ASCII bytes at a time, otherwise one character at a time. */
static int is_utf8(uint8_t const * d, size_t n) {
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
LEAN_EXPORT lean_obj_res json_lib_slice(b_lean_obj_arg a, size_t i, size_t j) {
    size_t size = lean_sarray_size(a);
    if (j > size) j = size;
    size_t n = i < j ? j - i : 0;
    uint8_t const * d = lean_sarray_cptr(a) + (n ? i : 0);
    if (!is_utf8(d, n)) return lean_mk_string("");
    return make_string(d, n);
}

/* A position given as `Nat`: one that is not a scalar is beyond every array. */
static inline size_t position(b_lean_obj_arg n) { return lean_is_scalar(n) ? lean_unbox(n) : SIZE_MAX; }

/* `JsonLib.Internal.extractStringC a i j h` = `extractString a i j h` = `String.fromUTF8 (a.extract i j) h`
   (`JsonLib/Internal/Text.lean`): the bytes from `i` to `j`, which are UTF-8 (`h`, which is not passed), as a string. */
LEAN_EXPORT lean_obj_res json_lib_extract(b_lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    size_t size = lean_sarray_size(a);
    size_t b = position(i), e = position(j);
    if (e > size) e = size;
    size_t n = b < e ? e - b : 0;
    return make_string(lean_sarray_cptr(a) + (n ? b : 0), n);
}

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
    char buffer[20];
    char * p = digits(buffer + 20, u);
    return push_ascii(s, p, (size_t)(buffer + 20 - p));
}

/* `JsonLib.Internal.pushPointC s u f` = `pushPoint s u f` (`JsonLib/Internal/Write.lean`): `s`, the digits of `u / 10^f`, a point,
   and the last `f` digits of `u`, with zeros in front. */
LEAN_EXPORT lean_obj_res json_lib_push_point(lean_obj_arg s, uint64_t u, b_lean_obj_arg fo) {
    size_t f = position(fo);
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
        size_t p = i + k;
        if ((p < size ? d[p] : 0) != t[k]) return 0;
    }
    return 1;
}
