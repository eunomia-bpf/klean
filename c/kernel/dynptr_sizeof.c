#include <stdint.h>
typedef uint32_t u32;
typedef uint64_t u64;
struct bpf_dynptr_kern {
  void *data;
  u32 size;
  u32 offset;
} __attribute__((aligned(8)));
struct bpf_dynptr_file_impl {
  u64 offset;
  u64 size;
};
/* Extract of kernel/bpf/helpers.c `bpf_dynptr_get_type` and `__bpf_dynptr_size`.
 * DYNPTR_RDONLY_BIT = BIT(31), DYNPTR_TYPE_SHIFT = 28,
 * DYNPTR_SIZE_MASK = 0xFFFFFF, BPF_DYNPTR_TYPE_FILE = enum value 6. */
u64 __bpf_dynptr_size(const struct bpf_dynptr_kern *ptr)
{
  /* inlined form of the kernel's `bpf_dynptr_get_type(ptr) == BPF_DYNPTR_TYPE_FILE` */
  if (((ptr->size & ~(1u << 31)) >> 28) == 6) {
    struct bpf_dynptr_file_impl *df = ptr->data;
    return df->size;
  }
  return ptr->size & 0xFFFFFF;
}
int main(void) {
  struct bpf_dynptr_kern p = {0, (1u << 28) | 16u, 0};
  if (__bpf_dynptr_size(&p) != 16u) return 1;
  struct bpf_dynptr_kern q = {0, (1u << 28) | 16u | (1u << 31), 0};
  if (__bpf_dynptr_size(&q) != 16u) return 2;
  struct bpf_dynptr_file_impl f = {0, 4096u};
  struct bpf_dynptr_kern r = {&f, (6u << 28) | 16u, 0};
  if (__bpf_dynptr_size(&r) != 4096u) return 3;
  return 0;
}
