/* Compiled-C harness for c/kernel/ringbuf_space.c. */
#include <stdint.h>
struct bpf_ringbuf { unsigned long mask; int overwrite_mode; };
int bpf_ringbuf_has_space(const struct bpf_ringbuf *rb, unsigned long np,
                          unsigned long cp, unsigned long pp);
int main(void) {
  struct bpf_ringbuf rb = {15, 0};
  if (bpf_ringbuf_has_space(&rb, 15, 0, 0) != 1) return 1;   /* span == mask fits */
  if (bpf_ringbuf_has_space(&rb, 16, 0, 0) != 0) return 2;   /* span > mask fails */
  if (bpf_ringbuf_has_space(&rb, 4, 0, 0) != 1) return 3;
  rb.overwrite_mode = 1;
  if (bpf_ringbuf_has_space(&rb, 16, 0, 0) != 0) return 4;   /* still bounded by pend */
  if (bpf_ringbuf_has_space(&rb, 16, 0, 1) != 1) return 5;   /* pend absorbs 1 */
  return 0;
}
