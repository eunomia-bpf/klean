/* Compiled-C harness for c/kernel/dynptr_set_size.c. */
#include <stdint.h>
uint32_t bpf_dynptr_set_size_bits(uint32_t size, uint64_t new_size);
int main(void) {
  if (bpf_dynptr_set_size_bits(0x10000010u, 32u) != 0x10000020u) return 1; /* type 1 kept, size replaced */
  if (bpf_dynptr_set_size_bits(0x10000010u, 0x123456u) != 0x10123456u) return 2; /* only low 24 bits */
  if (bpf_dynptr_set_size_bits(0x80000003u, 0u) != 0x80000000u) return 3; /* rdonly kept */
  if (bpf_dynptr_set_size_bits(0x00000010u, 16u) != 0x00000010u) return 4; /* same size */
  if (bpf_dynptr_set_size_bits(0xF0000003u, 0xFFFFFFu) != 0xF0FFFFFFu) return 5;
  return 0;
}
