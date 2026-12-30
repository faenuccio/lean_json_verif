// What the Lean drivers ask the allocators and the system for. Lean allocates with mimalloc, and large
// integers with the C library. The argument of each function is not used: it only keeps the compiler from
// taking two calls for one.
#define _GNU_SOURCE
#include <lean/mimalloc.h>
#ifndef __APPLE__
#include <malloc.h>
#endif
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <sys/resource.h>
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
#ifdef __APPLE__
  // macOS has neither `malloc_trim` nor `mallinfo`: only the blocks of mimalloc are counted. Only for `bench.py check`.
  mi_heap_visit_blocks(mi_heap_main(), true, add, &sum);
  return sum;
#else
  malloc_trim(0);
  mi_heap_visit_blocks(mi_heap_main(), true, add, &sum);
  struct mallinfo rest = mallinfo();  // Lean links against a C library without `mallinfo2`; enough up to 2 GB
  return sum + (unsigned)rest.uordblks + (unsigned)rest.hblkhd;
#endif
}

// How often this process needed a new page of memory from the system.
uint64_t bench_page_faults(uint64_t unused) {
  struct rusage usage;
  getrusage(RUSAGE_SELF, &usage);
  return (uint64_t)usage.ru_minflt;
}

// Keep this thread on the processor number `i` of those that the process may use, so that no two share one. 1 if it worked.
uint64_t bench_pin(uint64_t i, uint64_t unused) {
#ifdef __APPLE__
  return 0;  // macOS cannot keep a thread on one processor
#else
  cpu_set_t all, one;
  sched_getaffinity(0, sizeof all, &all);
  CPU_ZERO(&one);
  for (int cpu = 0; cpu < CPU_SETSIZE; cpu++)
    if (CPU_ISSET(cpu, &all) && i-- == 0) CPU_SET(cpu, &one);
  return sched_setaffinity(0, sizeof one, &one) == 0;
#endif
}

// The processor time of all threads of this process, in nanoseconds.
uint64_t bench_processor_time(uint64_t unused) {
  struct timespec now;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &now);
  return (uint64_t)now.tv_sec * 1000000000u + now.tv_nsec;
}
