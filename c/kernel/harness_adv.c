/* Compiled-C harness for c/kernel/dynptr_adv.c. */
#include <stdint.h>
struct bpf_dynptr_kern { void *data; uint32_t size; uint32_t offset; };
void bpf_dynptr_advance_offset_bits(struct bpf_dynptr_kern *ptr, uint64_t off);
int main(void) {
  struct bpf_dynptr_kern p = {0, 16u, 1u};
  bpf_dynptr_advance_offset_bits(&p, 4u);
  if (p.offset != 5u) return 1;
  bpf_dynptr_advance_offset_bits(&p, 7u);
  if (p.offset != 12u) return 2;
  bpf_dynptr_advance_offset_bits(&p, ((uint64_t)1 << 32) + 1u);
  if (p.offset != 13u) return 3;
  if (p.size != 16u) return 4;
  bpf_dynptr_advance_offset_bits(&p, 0u);
  if (p.offset != 13u) return 5;
  return 0;
}
