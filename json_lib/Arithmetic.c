/* Counts how often the functions for large integers (GMP) are called, from wherever it is. The linker puts `__wrap_f` in
   the place of each `f` named in the lakefile; `__real_f` is the function itself. No header is needed, since the C compiler that comes
   with Lean has none. */

typedef unsigned long long word;

static word calls = 0;

#define UNARY(f) \
  extern void *__real_##f(void *); \
  void *__wrap_##f(void *a) { calls++; return __real_##f(a); }
#define BINARY(f) \
  extern void *__real_##f(void *, void *); \
  void *__wrap_##f(void *a, void *b) { calls++; return __real_##f(a, b); }

BINARY(lean_nat_pow)
UNARY(lean_nat_log2)
BINARY(lean_nat_big_add)
BINARY(lean_nat_big_sub)
BINARY(lean_nat_big_mul)
BINARY(lean_nat_big_div)
BINARY(lean_nat_big_mod)
BINARY(lean_nat_big_shiftl)
BINARY(lean_nat_big_shiftr)

/* The argument keeps the compiler from making one call of several. */
word arithmetic_calls(word unused) { (void) unused; return calls; }
