#include <stdint.h>
typedef uint32_t u32;
/* Extract of kernel/bpf/ringbuf.c `bpf_ringbuf_commit` header finalization:
 * clears BPF_RINGBUF_BUSY_BIT (1u << 31), sets BPF_RINGBUF_DISCARD_BIT
 * (1u << 30) when discarding, and publishes the final length in hdr->len. */
struct bpf_ringbuf_hdr {
  u32 len;
  u32 pg_off;
};
u32 bpf_ringbuf_commit_len(struct bpf_ringbuf_hdr *hdr, int discard)
{
  u32 new_len = hdr->len ^ (1u << 31);
  if (discard)
    new_len |= (1u << 30);
  hdr->len = new_len;
  return new_len;
}
int main(void) {
  struct bpf_ringbuf_hdr h = {0x80000010u, 0};
  u32 r = bpf_ringbuf_commit_len(&h, 1);
  return (r != 0x40000010u) || (h.len != 0x40000010u);
}
