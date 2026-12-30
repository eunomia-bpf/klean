/* Compiled-C harness for c/kernel/ringbuf_commit_len.c. */
#include <stdint.h>
struct bpf_ringbuf_hdr { uint32_t len; uint32_t pg_off; };
uint32_t bpf_ringbuf_commit_len(struct bpf_ringbuf_hdr *hdr, int discard);
int main(void) {
  struct bpf_ringbuf_hdr h = {0x80000010u, 7u};
  if (bpf_ringbuf_commit_len(&h, 0) != 0x10u) return 1;        /* busy cleared */
  if (h.len != 0x10u) return 2;
  if (h.pg_off != 7u) return 3;
  h.len = 0x80000010u;
  if (bpf_ringbuf_commit_len(&h, 1) != 0x40000010u) return 4;   /* discard set */
  if (h.len != 0x40000010u) return 5;
  if (h.pg_off != 7u) return 6;
  h.len = 0x80000000u;
  if (bpf_ringbuf_commit_len(&h, 1) != 0x40000000u) return 7;   /* zero payload */
  h.len = 0x00000020u;
  if (bpf_ringbuf_commit_len(&h, 0) != 0x80000020u) return 8;   /* xor sets busy if clear */
  h.len = 0x80000010u;
  if (bpf_ringbuf_commit_len(&h, 0) != 0x10u) return 9;
  if (h.len != 0x10u) return 10;
  return 0;
}
