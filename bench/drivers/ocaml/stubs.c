// What the driver of yojson asks the system for: a clock in nanoseconds and the count of new pages.
#define _GNU_SOURCE
#include <stdint.h>
#include <sys/resource.h>
#include <time.h>

#include <caml/mlvalues.h>

intnat bench_now(value unit) {
  struct timespec now;
  clock_gettime(CLOCK_MONOTONIC, &now);
  return (intnat)now.tv_sec * 1000000000 + now.tv_nsec;
}
value bench_now_byte(value unit) { return Val_long(bench_now(unit)); }

// How often this process needed a new page of memory from the system.
intnat bench_faults(value unit) {
  struct rusage usage;
  getrusage(RUSAGE_SELF, &usage);
  return (intnat)usage.ru_minflt;
}
value bench_faults_byte(value unit) { return Val_long(bench_faults(unit)); }
