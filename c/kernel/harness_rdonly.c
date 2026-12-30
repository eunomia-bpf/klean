/* Compiled-C harness for c/kernel/dynptr_rdonly.c. */
#include <stdint.h>
typedef _Bool bool;
struct bpf_dynptr_kern {
  void *data;
  uint32_t size;
  uint32_t offset;
} __attribute__((aligned(8)));
bool __bpf_dynptr_is_rdonly(const struct bpf_dynptr_kern *ptr);
int main(void) {
  struct bpf_dynptr_kern p = {0, 0x80000000u, 0};
  if (!__bpf_dynptr_is_rdonly(&p)) return 1;
  struct bpf_dynptr_kern q = {0, 0x7fffffffu, 0};
  if (__bpf_dynptr_is_rdonly(&q)) return 2;
  struct bpf_dynptr_kern r = {0, 0xffffff00u, 7};
  if (!__bpf_dynptr_is_rdonly(&r)) return 3;
  return 0;
}
