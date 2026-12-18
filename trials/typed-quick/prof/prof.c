// SIGPROF sampler: records the program counter every millisecond of CPU time; writes PROF_OUT at exit.
#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <ucontext.h>
#define MAXS 4000000
static unsigned long *samples; static long n;
static void handler(int sig, siginfo_t *si, void *ctx) {
  (void)sig; (void)si;
  ucontext_t *uc = (ucontext_t *)ctx;
  if (n < MAXS) samples[n++] = (unsigned long)uc->uc_mcontext.gregs[REG_RIP];
}
static void done(void) {
  struct itimerval z = {0}; setitimer(ITIMER_PROF, &z, 0);
  const char *out = getenv("PROF_OUT"); if (!out) return;
  FILE *f = fopen(out, "w"); if (!f) return;
  FILE *m = fopen("/proc/self/maps", "r"); char line[4096];
  while (m && fgets(line, sizeof line, m)) fprintf(f, "M %s", line);
  if (m) fclose(m);
  for (long i = 0; i < n; i++) fprintf(f, "%lx\n", samples[i]);
  fclose(f);
}
__attribute__((constructor)) static void init(void) {
  samples = malloc(sizeof(unsigned long) * MAXS);
  struct sigaction sa; memset(&sa, 0, sizeof sa); sa.sa_sigaction = handler; sa.sa_flags = SA_SIGINFO | SA_RESTART;
  sigaction(SIGPROF, &sa, 0);
  struct itimerval t = {{0, 1000}, {0, 1000}}; setitimer(ITIMER_PROF, &t, 0);
  atexit(done);
}
