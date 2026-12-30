#include <stdint.h>
typedef uint32_t u32;
/* Extract of kernel/bpf/ringbuf.c `ringbuf_total_data_sz` (verbatim logic). */
struct bpf_ringbuf {
  unsigned long mask;
  int overwrite_mode;
};
u32 ringbuf_total_data_sz(const struct bpf_ringbuf *rb)
{
  return rb->mask + 1;
}
int main(void) {
  struct bpf_ringbuf rb = {15, 0};
  u32 r = ringbuf_total_data_sz(&rb);
  return r - 16u;
}
