/* Compiled-C harness for c/kernel/dynptr_sizeof.c. */
#include <stdint.h>
typedef uint32_t u32;
typedef uint64_t u64;
struct bpf_dynptr_kern {
  void *data;
  uint32_t size;
  uint32_t offset;
} __attribute__((aligned(8)));
struct bpf_dynptr_file_impl {
  uint64_t offset;
  uint64_t size;
};
u64 __bpf_dynptr_size(const struct bpf_dynptr_kern *ptr);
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
