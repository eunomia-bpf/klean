/* Compiled-C harness for c/kernel/ringbuf_reserve_pend.c. */
#include <stdint.h>
struct bpf_ringbuf_hdr { uint32_t len; uint32_t pg_off; };
unsigned long ringbuf_scan_pending(const struct bpf_ringbuf_hdr *base,
                                  unsigned long prod_pos, unsigned long pend_pos,
                                  unsigned long mask);
/* Record headers are 8 bytes each; a payload of n has span (n + 8 + 7) & ~7. */
int main(void) {
  struct bpf_ringbuf_hdr h[16] = {{0,0}};
  /* payload 16 -> span 24, payload 0 -> span 8: 16 + 24 + 8 = 48 */
  h[0].len = 8u; h[2].len = 16u; h[5].len = 0u; h[6].len = 0u;
  if (ringbuf_scan_pending(h, 48, 0, 63) != 48) return 1;
  if (ringbuf_scan_pending(h, 48, 16, 63) != 48) return 2;
  if (ringbuf_scan_pending(h, 48, 48, 63) != 48) return 3;
  h[2].len = 16u | (1u << 31);                     /* busy record at 16 */
  if (ringbuf_scan_pending(h, 48, 0, 63) != 16) return 4;
  h[2].len = 8u | (1u << 30);                      /* discard cleared: span 16 */
  h[3].len = 16u; h[5].len = 16u; h[8].len = 0u;
  /* 16 + 16 + 24 + 8 = 64 */
  if (ringbuf_scan_pending(h, 64, 0, 63) != 64) return 5;
  h[0].len = 0u;                                   /* span 8 */
  if (ringbuf_scan_pending(h, 8, 0, 63) != 8) return 6;
  h[0].len = 16u;                                  /* span 24 */
  if (ringbuf_scan_pending(h, 24, 0, 63) != 24) return 7;
  h[0].len = 0u; h[1].len = 0u;
  if (ringbuf_scan_pending(h, 8, 0, 3) != 8) return 8;  /* masked offset wraps */
  return 0;
}
