// What the Lean drivers ask the allocators and the system for. Lean allocates with mimalloc, and large
// integers with the C library. The argument of each function is not used: it only keeps the compiler from
// taking two calls for one.
#include <lean/mimalloc.h>
#include <malloc.h>
#include <stdbool.h>
#include <stdint.h>
#include <time.h>

#pragma GCC diagnostic ignored "-Wdeprecated-declarations"

static bool add(const mi_heap_t *heap, const mi_heap_area_t *area, void *block, size_t size, void *sum) {
  if (block) *(uint64_t *)sum += size;
  return true;
}

// Give free memory back to the system, and count the bytes of all blocks in use.
uint64_t bench_live(uint64_t unused) {
  uint64_t sum = 0;
  mi_collect(true);
  malloc_trim(0);
  mi_heap_visit_blocks(mi_heap_main(), true, add, &sum);
  struct mallinfo rest = mallinfo();  // Lean links against a C library without `mallinfo2`; enough up to 2 GB
  return sum + (unsigned)rest.uordblks + (unsigned)rest.hblkhd;
}

// The processor time of all threads of this process, in nanoseconds.
uint64_t bench_processor_time(uint64_t unused) {
  struct timespec now;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &now);
  return (uint64_t)now.tv_sec * 1000000000u + now.tv_nsec;
}
