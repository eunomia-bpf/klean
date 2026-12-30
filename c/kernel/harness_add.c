/* Compiled-C harness for c/kernel/ringbuf_add.c. */
#include <stdint.h>
struct bpf_ringbuf { unsigned long mask; int overwrite_mode; };
uint32_t ringbuf_add_record_sz(const struct bpf_ringbuf *rb, uint32_t size);
int main(void) {
  struct bpf_ringbuf rb = {15UL, 0};
  if (ringbuf_add_record_sz(&rb, 8u) != 0u) return 1;          /* 8+8=16 fits 16 */
  if (ringbuf_add_record_sz(&rb, 9u) != 1u) return 2;          /* 24 > 16 */
  if (ringbuf_add_record_sz(&rb, 0u) != 0u) return 3;          /* 0+8=8 fits */
  if (ringbuf_add_record_sz(&rb, 1073741823u) != 1u) return 4; /* record limit, 16-byte ring */
  if (ringbuf_add_record_sz(&rb, 1073741824u) != 1u) return 5; /* over record limit */
  struct bpf_ringbuf big = {4294967295UL, 0};
  if (ringbuf_add_record_sz(&big, 1073741823u) != 1u) return 6; /* total wraps to 0 */
  struct bpf_ringbuf mid = {8191UL, 1};
  if (ringbuf_add_record_sz(&mid, 8000u) != 0u) return 7;      /* 8008 <= 8192 */
  if (ringbuf_add_record_sz(&mid, 8001u) != 0u) return 8;      /* 8016 <= 8192 */
  if (ringbuf_add_record_sz(&mid, 8176u) != 0u) return 9;      /* 8184 <= 8192 */
  if (ringbuf_add_record_sz(&mid, 8177u) != 0u) return 10;     /* 8192 <= 8192 */
  if (ringbuf_add_record_sz(&mid, 8185u) != 1u) return 11;     /* 8200 > 8192 */
  return 0;
}
