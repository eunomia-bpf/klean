#include <stdint.h>
typedef uint32_t u32;
/* Extract of kernel/bpf/ringbuf.c `__bpf_ringbuf_reserve`: header publication
 * `hdr->len = size | BPF_RINGBUF_BUSY_BIT; hdr->pg_off = pg_off;`.
 * Returns the published length (with the BUSY bit set). */
struct bpf_ringbuf_hdr {
  u32 len;
  u32 pg_off;
};
u32 ringbuf_write_hdr(struct bpf_ringbuf_hdr *hdr, u32 size, u32 pg_off)
{
  u32 new_len = size | (1u << 31);
  hdr->len = new_len;
  hdr->pg_off = pg_off;
  return new_len;
}
int main(void) {
  struct bpf_ringbuf_hdr h = {0, 0};
  u32 r = ringbuf_write_hdr(&h, 16u, 3u);
  return (r != 0x80000010u) || (h.pg_off != 3u);
}
