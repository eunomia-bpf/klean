/* Compiled-C harness for c/kernel/dynptr_set.c. */
#include <stdint.h>
typedef uint32_t u32;
struct bpf_dynptr_kern {
  void *data;
  u32 size;
  u32 offset;
} __attribute__((aligned(8)));
void bpf_dynptr_set_rdonly(struct bpf_dynptr_kern *ptr);
void bpf_dynptr_set_type(struct bpf_dynptr_kern *ptr, u32 type);
int main(void) {
  struct bpf_dynptr_kern p = {0, 3u, 0};
  bpf_dynptr_set_rdonly(&p);
  if (p.size != 0x80000003u) return 1;
  bpf_dynptr_set_rdonly(&p);
  if (p.size != 0x80000003u) return 2;
  struct bpf_dynptr_kern q = {0, 3u, 0};
  bpf_dynptr_set_type(&q, 1u);
  if (q.size != 0x10000003u) return 3;
  return 0;
}
