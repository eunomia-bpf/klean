/* Compiled-C harness for c/kernel/ringbuf_wakeup.c. */
#include <stdint.h>
struct bpf_ringbuf { unsigned long mask; unsigned long consumer_pos; };
int ringbuf_commit_wake(const struct bpf_ringbuf *rb, unsigned long rec_pos, uint64_t flags);
int main(void) {
  struct bpf_ringbuf rb = {15UL, 4UL};
  if (ringbuf_commit_wake(&rb, 4UL, 0UL) != 1) return 1;        /* caught up, adaptive */
  if (ringbuf_commit_wake(&rb, 5UL, 0UL) != 0) return 2;        /* consumer behind */
  if (ringbuf_commit_wake(&rb, 5UL, 1UL) != 0) return 3;        /* NO_WAKEUP */
  if (ringbuf_commit_wake(&rb, 4UL, 1UL) != 0) return 4;        /* NO_WAKEUP suppresses */
  if (ringbuf_commit_wake(&rb, 5UL, 2UL) != 1) return 5;        /* FORCE_WAKEUP */
  if (ringbuf_commit_wake(&rb, 5UL, 3UL) != 1) return 6;        /* FORCE_WAKEUP wins */
  struct bpf_ringbuf w = {15UL, 0x14UL};                         /* 20 & 15 = 4 */
  if (ringbuf_commit_wake(&w, 4UL, 0UL) != 1) return 7;         /* masked consumer */
  if (ringbuf_commit_wake(&w, 20UL, 0UL) != 0) return 8;        /* unmasked mismatch */
  struct bpf_ringbuf z = {0UL, 7UL};                             /* all masked to 0 */
  if (ringbuf_commit_wake(&z, 0UL, 0UL) != 1) return 9;
  return 0;
}
