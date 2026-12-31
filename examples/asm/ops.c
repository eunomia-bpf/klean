void barrier(void) { __asm__ volatile("" ::: "memory"); }

#if defined(__x86_64__)
void swap_bytes(void) { __asm__ volatile("bswapq %%rax" ::: "rax"); }
void fence(void) { __asm__ volatile("mfence" ::: "memory"); }
#elif defined(__aarch64__)
void swap_bytes(void) { __asm__ volatile("rev x0, x1" ::: "x0"); }
void fence(void) { __asm__ volatile("dmb ish" ::: "memory"); }
#endif
