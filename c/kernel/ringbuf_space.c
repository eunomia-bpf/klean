#include <stdint.h>
/* Extract of kernel/bpf/ringbuf.c `bpf_ringbuf_has_space` (verbatim logic). */
struct bpf_ringbuf {
  unsigned long mask;
  int overwrite_mode;
};
static int bpf_ringbuf_has_space(const struct bpf_ringbuf *rb,
                                 unsigned long new_prod_pos,
                                 unsigned long cons_pos,
                                 unsigned long pend_pos) {
  if (new_prod_pos - pend_pos > rb->mask)
    return 0;
  if (rb->overwrite_mode)
    return 1;
  if (new_prod_pos - cons_pos > rb->mask)
    return 0;
  return 1;
}
int main(void) {
  struct bpf_ringbuf rb = {15, 0};
  int r = bpf_ringbuf_has_space(&rb, 4, 0, 0);
  return r - 1;
}
