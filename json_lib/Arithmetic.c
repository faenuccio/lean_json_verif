/* Counts how often the functions for large integers (GMP) are called, from wherever it is: the arithmetic,
   and the conversions that make a large integer. Comparisons are not counted: they are cheap, and `Nat.repr` in core makes
   one for each number. The linker puts `__wrap_f` in the place of each `f` named in the lakefile;
   `__real_f` is the function itself. This needs a linker for ELF, the format of programs on Linux. No header is needed, since
   the C compiler that comes with Lean has none. */

typedef unsigned long long word;

static word calls = 0;

#define UNARY(f) \
  extern void *__real_##f(void *); \
  void *__wrap_##f(void *a) { calls++; return __real_##f(a); }
#define BINARY(f) \
  extern void *__real_##f(void *, void *); \
  void *__wrap_##f(void *a, void *b) { calls++; return __real_##f(a, b); }
#define FROM_WORD(f) \
  extern void *__real_##f(word); \
  void *__wrap_##f(word a) { calls++; return __real_##f(a); }

BINARY(lean_nat_pow)
BINARY(lean_nat_big_add)
BINARY(lean_nat_big_sub)
BINARY(lean_nat_big_mul)
BINARY(lean_nat_big_div)
BINARY(lean_nat_big_mod)
BINARY(lean_nat_big_shiftl)
BINARY(lean_nat_big_shiftr)
BINARY(lean_nat_overflow_mul)
BINARY(lean_int_big_add)
BINARY(lean_int_big_sub)
BINARY(lean_int_big_mul)
BINARY(lean_int_big_div)
BINARY(lean_int_big_mod)
BINARY(lean_int_big_ediv)
BINARY(lean_int_big_emod)

UNARY(lean_nat_log2)
UNARY(lean_int_big_neg)
UNARY(lean_big_int_to_nat)

/* The texts of the names in derived writers (`JsonLib/Internal/Object.lean`): constants, computed at their first use. */
UNARY(lp_JsonLib_JsonLib_Internal_nameText)
UNARY(lp_JsonLib_JsonLib_Internal_nextNameText)
UNARY(lp_JsonLib_JsonLib_Internal_quoted)

FROM_WORD(lean_big_usize_to_nat)
FROM_WORD(lean_big_uint64_to_nat)
FROM_WORD(lean_big_size_t_to_int)
FROM_WORD(lean_big_int64_to_int)

/* The argument keeps the compiler from making one call of several. */
word arithmetic_calls(word unused) { (void) unused; return calls; }
