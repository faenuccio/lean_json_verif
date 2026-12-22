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

/* ---- Strings written ---- */

/* `s` with room for `extra` more bytes, not shared: `s` itself if it is not shared and has the room, otherwise a copy with at least
   twice the capacity. */
static lean_obj_res with_room(lean_obj_arg s, size_t extra) {
    lean_string_object * o = lean_to_string(s);
    size_t size = o->m_size; /* with the terminating NUL */
    if (LEAN_LIKELY(lean_is_exclusive(s) && size + extra <= o->m_capacity)) return s;
    size_t want = size + extra, capacity = 2 * o->m_capacity;
    if (capacity < want) capacity = want;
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
LEAN_EXPORT lean_obj_res json_lib_push_string(uint8_t ascii, lean_obj_arg out, b_lean_obj_arg s) {
    size_t n = lean_string_size(s) - 1;
    uint8_t const * src = (uint8_t const *)lean_string_cstr(s);
    uint8_t const * end = src + n;
    uint8_t const high = ascii ? 0x80 : 0;
    out = with_room(out, n + 3);
    lean_string_object * o = lean_to_string(out);
    size_t length = o->m_length, before = o->m_size;
    char * p = o->m_data + o->m_size - 1;
    char * limit = o->m_data + o->m_capacity - 1; /* room for the NUL */
#define ROOM(k) do { if ((size_t)(limit - p) < (size_t)(k)) { \
        o->m_size = (size_t)(p - o->m_data) + 1; out = with_room(out, (k) + 1); o = lean_to_string(out); \
        p = o->m_data + o->m_size - 1; limit = o->m_data + o->m_capacity - 1; } } while (0)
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

/* ---- Numbers read as floats ---- */

/* `JsonLib.Internal.floatAtLean`, which is `floatAt` compiled from its definition in Lean: it decides where the routine does not. It
   takes `a` as its own. */
extern double json_lib_float_at_lean(lean_obj_arg a, size_t i, size_t e);

static double const exact_powers[23] = {1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
    1e17, 1e18, 1e19, 1e20, 1e21, 1e22};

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
    if (w < (1ULL << 53) && q >= -22 && q <= 22) {
        double d = (double)w;
        d = q < 0 ? d / exact_powers[-q] : d * exact_powers[q];
        return neg ? -d : d;
    }
    /* The entry `K = 324 - q` of the tables, for `q` from 324 down to -292. */
    if (q > 324 || 324 - q >= (int64_t)lean_array_size(high) || 324 - q >= (int64_t)lean_array_size(low)) goto slow;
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
        if ((m & 1) && rest == 0 && mid <= 2) goto slow;
        if (!(m & 1) && rest == (1ULL << shift) - 1 && mid >= UINT64_MAX - 2) goto slow;
        uint64_t mant = (m + 1) >> 1;
        int64_t be = 63 + u - lz + l2 + 1023;
        if (mant == (1ULL << 53)) { mant >>= 1; be++; }
        if (be <= 0 || be >= 2047) goto slow;
        uint64_t bits = ((uint64_t)be << 52) | (mant & ((1ULL << 52) - 1)) | ((uint64_t)neg << 63);
        double d;
        __builtin_memcpy(&d, &bits, 8);
        return d;
    }
slow:
    lean_inc(a);
    return json_lib_float_at_lean(a, i, e);
}
