#include <stdint.h>
typedef uint32_t u32;
struct bpf_dynptr_kern {
  void *data;
  u32 size;
  u32 offset;
} __attribute__((aligned(8)));
/* Extract of kernel/bpf/helpers.c `bpf_dynptr_set_rdonly` and
 * `bpf_dynptr_set_type`: set the read-only bit / the type tag in `ptr->size`. */
void bpf_dynptr_set_rdonly(struct bpf_dynptr_kern *ptr)
{
  ptr->size = ptr->size | (1u << 31);
}
void bpf_dynptr_set_type(struct bpf_dynptr_kern *ptr, u32 type)
{
  ptr->size = ptr->size | (type << 28);
}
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
