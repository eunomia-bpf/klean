#include <stdint.h>
typedef uint32_t u32;
typedef uint64_t u64;
/* Extract of kernel/bpf/helpers.c `bpf_dynptr_set_size` (non-file path):
 * preserves the metadata bits (type tag and read-only bit) and installs the new
 * 24-bit payload size. */
struct bpf_dynptr_kern {
  void *data;
  u32 size;
  u32 offset;
};
#define DYNPTR_SIZE_MASK 0xFFFFFFu
u32 bpf_dynptr_set_size_bits(u32 size, u64 new_size)
{
  u32 metadata = size & ~DYNPTR_SIZE_MASK;
  return ((u32)new_size | metadata);
}
int main(void) {
  u32 r = bpf_dynptr_set_size_bits(0x10000010u, 32u);
  return r - 0x10000020u;
}
