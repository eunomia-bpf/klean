#include <stdint.h>
typedef uint32_t u32;
/* Extract of kernel/bpf/ringbuf.c: the size checks of `__bpf_ringbuf_reserve`
 * (record limit `RINGBUF_MAX_RECORD_SZ = UINT_MAX/4`, rounded record length
 * `round_up(size + BPF_RINGBUF_HDR_SZ, 8)`, compare against the ring total
 * `rb->mask + 1` as `ringbuf_total_data_sz` returns it, a `u32`);
 * returns 0 when the record fits, otherwise 1. */
struct bpf_ringbuf {
  unsigned long mask;
  int overwrite_mode;
};
#define RINGBUF_MAX_RECORD_SZ (4294967295u / 4u)
u32 ringbuf_add_record_sz(const struct bpf_ringbuf *rb, u32 size)
{
  u32 len, total;
  if (size > RINGBUF_MAX_RECORD_SZ)
    return 1;
  len = (size + 8u + 7u) & ~7u;
  total = (u32)(rb->mask + 1);
  if (len > total)
    return 1;
  return 0;
}
int main(void) {
  struct bpf_ringbuf rb = {15UL, 0};
  u32 r = ringbuf_add_record_sz(&rb, 8u);
  return r;
}
