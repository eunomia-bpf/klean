#include <stdint.h>
typedef int64_t u64;
/* Verbatim logic of kernel/bpf/helpers.c `bpf_dynptr_check_size`:
 * DYNPTR_MAX_SIZE = (1UL << 24) - 1; -E2BIG == -7. */
int bpf_dynptr_check_size(u64 size)
{
  return size > 16777215u ? -7 : 0;
}
int main(void) {
  int r = bpf_dynptr_check_size(16u);
  if (r != 0) return 1;
  int s = bpf_dynptr_check_size(16777216u);
  if (s != -7) return 2;
  return 0;
}
