#include <stdint.h>
typedef uint64_t u64;
/* Extract of kernel/bpf/ringbuf.c `bpf_ringbuf_commit` wakeup decision:
 * consumer position is masked by `rb->mask`; `BPF_RB_FORCE_WAKEUP` (1<<1)
 * queues the work unconditionally; otherwise the work is queued when the
 * consumer caught up at the record position and `BPF_RB_NO_WAKEUP` (1<<0)
 * is clear. Returns 1 when the work item is queued, 0 otherwise. */
struct bpf_ringbuf {
  unsigned long mask;
  unsigned long consumer_pos;
};
int ringbuf_commit_wake(const struct bpf_ringbuf *rb, unsigned long rec_pos, u64 flags)
{
  unsigned long cons_pos = rb->consumer_pos & rb->mask;
  if (flags & 2UL)
    return 1;
  if (cons_pos == rec_pos && !(flags & 1UL))
    return 1;
  return 0;
}
int main(void) {
  struct bpf_ringbuf rb = {15UL, 4UL};
  int r = ringbuf_commit_wake(&rb, 4UL, 0UL);
  return r - 1;
}
