/* Compiled-C harness for c/kernel/ringbuf_avail.c. */
#include <stdint.h>
typedef unsigned long ulong;
struct bpf_ringbuf {
  unsigned long mask;
  int overwrite_mode;
  unsigned long consumer_pos;
  unsigned long producer_pos;
  unsigned long overwrite_pos;
};
ulong ringbuf_avail_data_sz(const struct bpf_ringbuf *rb);
int main(void) {
  struct bpf_ringbuf rb = {15UL, 0, 0, 12, 0};
  if (ringbuf_avail_data_sz(&rb) != 12UL) return 1;
  struct bpf_ringbuf ro = {15UL, 1, 4, 12, 8};
  if (ringbuf_avail_data_sz(&ro) != 4UL) return 2;
  struct bpf_ringbuf r2 = {31UL, 0, 8, 20, 0};
  if (ringbuf_avail_data_sz(&r2) != 12UL) return 3;
  struct bpf_ringbuf r3 = {15UL, 1, 0, 12, 12};
  if (ringbuf_avail_data_sz(&r3) != 0UL) return 4;
  return 0;
}
