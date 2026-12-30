#include <stdint.h>
typedef uint32_t u32;
/* Verbatim logic of kernel/bpf/ringbuf.c `bpf_ringbuf_round_up_hdr_len`:
 * clear the discard bit, add BPF_RINGBUF_HDR_SZ (8) and round up to 8. */
u32 bpf_ringbuf_round_up_hdr_len(u32 hdr_len)
{
  hdr_len &= ~(1u << 30);
  return (hdr_len + 8u + 7u) & ~7u;
}
int main(void) {
  u32 r = bpf_ringbuf_round_up_hdr_len(8u);
  if (r != 16u) return 1;
  return 0;
}
