#include <stdint.h>
typedef uint32_t u32;
typedef uint64_t u64;
/* Extract of kernel/bpf/helpers.c `bpf_dynptr_advance_offset` (non-file path):
 * the 32-bit offset in `struct bpf_dynptr_kern` advances by `off`. */
struct bpf_dynptr_kern {
  void *data;
  u32 size;
  u32 offset;
};
void bpf_dynptr_advance_offset_bits(struct bpf_dynptr_kern *ptr, u64 off)
{
  ptr->offset += off;
}
int main(void) {
  struct bpf_dynptr_kern p = {0, 16u, 1u};
  bpf_dynptr_advance_offset_bits(&p, 4u);
  return (int)p.offset - 5;
}
