/* Compiled-C harness for c/kernel/ringbuf_round.c. */
#include <stdint.h>
typedef uint32_t u32;
u32 bpf_ringbuf_round_up_hdr_len(u32 hdr_len);
int main(void) {
  if (bpf_ringbuf_round_up_hdr_len(8u) != 16u) return 1;
  if (bpf_ringbuf_round_up_hdr_len(4u) != 16u) return 2;
  if (bpf_ringbuf_round_up_hdr_len(16u) != 24u) return 3;
  if (bpf_ringbuf_round_up_hdr_len(9u) != 24u) return 4;
  if (bpf_ringbuf_round_up_hdr_len(0x40000008u) != 16u) return 5; /* discard bit cleared */
  return 0;
}
