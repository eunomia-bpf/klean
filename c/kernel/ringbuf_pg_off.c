#include <stdint.h>
typedef unsigned long size_t;
/* Extract of kernel/bpf/ringbuf.c `bpf_ringbuf_rec_pg_off`: page offset of a
 * record header from the ring buffer, rounded down (`>> PAGE_SHIFT`, 12). */
struct bpf_ringbuf {
  unsigned long mask;
  int overwrite_mode;
};
size_t bpf_ringbuf_rec_pg_off(const struct bpf_ringbuf *rb, const void *hdr)
{
  return ((const char *)hdr - (const char *)rb) >> 12;
}
int main(void) {
  struct bpf_ringbuf rb = {15, 0};
  char *hdr = (char *)&rb + 8192;
  return (int)bpf_ringbuf_rec_pg_off(&rb, hdr) - 2;
}
