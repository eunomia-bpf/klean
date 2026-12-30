#include <stdint.h>
typedef uint32_t u32;
typedef _Bool bool;
struct bpf_dynptr_kern {
  void *data;
  u32 size;
  u32 offset;
} __attribute__((aligned(8)));
/* Extract of kernel/bpf/helpers.c `__bpf_dynptr_is_rdonly`:
 * returns ptr->size & DYNPTR_RDONLY_BIT (BIT(31)) as a bool. */
bool __bpf_dynptr_is_rdonly(const struct bpf_dynptr_kern *ptr)
{
  return ptr->size & (1u << 31);
}
int main(void) {
  struct bpf_dynptr_kern p = {0, 0x80000000u, 0};
  if (!__bpf_dynptr_is_rdonly(&p)) return 1;
  struct bpf_dynptr_kern q = {0, 0x7fffffff, 0};
  if (__bpf_dynptr_is_rdonly(&q)) return 2;
  return 0;
}
