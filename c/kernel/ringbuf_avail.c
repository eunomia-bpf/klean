#include <stdint.h>
typedef unsigned long ulong;
/* Extract of kernel/bpf/ringbuf.c `ringbuf_avail_data_sz` (verbatim logic). */
struct bpf_ringbuf {
  unsigned long mask;
  int overwrite_mode;
  unsigned long consumer_pos;
  unsigned long producer_pos;
  unsigned long overwrite_pos;
};
static unsigned long min_ul(unsigned long a, unsigned long b)
{
  return a < b ? a : b;
}
unsigned long ringbuf_avail_data_sz(const struct bpf_ringbuf *rb)
{
  unsigned long cons_pos, prod_pos, over_pos;
  cons_pos = rb->consumer_pos;
  if (rb->overwrite_mode) {
    over_pos = rb->overwrite_pos;
    prod_pos = rb->producer_pos;
    return min_ul(prod_pos - cons_pos, prod_pos - over_pos);
  } else {
    prod_pos = rb->producer_pos;
    return prod_pos - cons_pos;
  }
}
int main(void) {
  struct bpf_ringbuf rb = {15, 0, 0, 12, 0};
  if (ringbuf_avail_data_sz(&rb) != 12) return 1;
  struct bpf_ringbuf ro = {15, 1, 4, 12, 8};
  if (ringbuf_avail_data_sz(&ro) != 4) return 2;
  return 0;
}
