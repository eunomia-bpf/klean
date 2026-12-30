/* Compiled-C harness for c/kernel/ringbuf_pg_off.c. */
#include <stdint.h>
#include <stddef.h>
unsigned long bpf_ringbuf_rec_pg_off(const void *rb, const void *hdr);
int main(void) {
  char buf[20000];
  if (bpf_ringbuf_rec_pg_off(buf, buf + 8192) != 2) return 1;
  if (bpf_ringbuf_rec_pg_off(buf, buf) != 0) return 2;
  if (bpf_ringbuf_rec_pg_off(buf, buf + 4096) != 1) return 3;
  if (bpf_ringbuf_rec_pg_off(buf, buf + 12288) != 3) return 4;
  if (bpf_ringbuf_rec_pg_off(buf, buf + 8191) != 1) return 5;
  return 0;
}
