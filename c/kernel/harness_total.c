/* Compiled-C harness for c/kernel/ringbuf_total.c. */
#include <stdint.h>
struct bpf_ringbuf { unsigned long mask; int overwrite_mode; };
uint32_t ringbuf_total_data_sz(const struct bpf_ringbuf *rb);
int main(void) {
  struct bpf_ringbuf rb = {15UL, 0};
  if (ringbuf_total_data_sz(&rb) != 16u) return 1;
  struct bpf_ringbuf r2 = {31UL, 1};
  if (ringbuf_total_data_sz(&r2) != 32u) return 2;
  return 0;
}
