#include <stdint.h>
typedef uint64_t u64;
/* Extract of kernel/bpf/ringbuf.c `__bpf_ringbuf_reserve` pending-position scan:
 * pending_pos advances over committed (non-busy) records, each rounded up to 8
 * bytes (`bpf_ringbuf_round_up_hdr_len`), while it is behind `prod_pos`; a
 * record with BPF_RINGBUF_BUSY_BIT (1u << 31) stops the scan. */
struct bpf_ringbuf_hdr {
  uint32_t len;
  uint32_t pg_off;
};
static uint32_t round_up_hdr_len(uint32_t hdr_len)
{
  hdr_len &= ~(1u << 30);
  return (hdr_len + 8u + 7u) & ~7u;
}
static void *rec_at(const struct bpf_ringbuf_hdr *base, unsigned long off)
{
  return (void *)((const char *)base + off);
}
unsigned long ringbuf_scan_pending(const struct bpf_ringbuf_hdr *base,
                                  unsigned long prod_pos, unsigned long pend_pos,
                                  unsigned long mask)
{
  unsigned long off = pend_pos & mask;
  while (prod_pos - pend_pos > 0) {
    const struct bpf_ringbuf_hdr *hdr = (const struct bpf_ringbuf_hdr *)rec_at(base, off);
    uint32_t hdr_len = hdr->len;
    if (hdr_len & (1u << 31))
      break;
    pend_pos += round_up_hdr_len(hdr_len);
    off = pend_pos & mask;
  }
  return pend_pos;
}
int main(void) {
  struct bpf_ringbuf_hdr hdrs[4] = {{16u, 0}, {16u, 0}, {16u, 0}, {16u, 0}};
  return (int)ringbuf_scan_pending(hdrs, 32, 0, 63) - 32;
}
