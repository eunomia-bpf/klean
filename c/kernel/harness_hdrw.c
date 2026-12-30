/* Compiled-C harness for c/kernel/ringbuf_hdr_write.c. */
#include <stdint.h>
struct bpf_ringbuf_hdr { uint32_t len; uint32_t pg_off; };
uint32_t ringbuf_write_hdr(struct bpf_ringbuf_hdr *hdr, uint32_t size, uint32_t pg_off);
int main(void) {
  struct bpf_ringbuf_hdr h = {0xdead, 0xbeef};
  if (ringbuf_write_hdr(&h, 16u, 3u) != 0x80000010u) return 1;
  if (h.len != 0x80000010u) return 2;
  if (h.pg_off != 3u) return 3;
  if (ringbuf_write_hdr(&h, 0u, 0u) != 0x80000000u) return 4;
  if (h.len != 0x80000000u) return 5;
  if (h.pg_off != 0u) return 6;
  if (ringbuf_write_hdr(&h, 0x7fffffffu, 0xffu) != 0xffffffffu) return 7;
  if (h.pg_off != 0xffu) return 8;
  return 0;
}
