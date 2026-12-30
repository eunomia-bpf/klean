/* Compiled-C harness for c/kernel/dynptr_size.c. */
#include <stdint.h>
typedef int64_t u64;
int bpf_dynptr_check_size(u64 size);
int main(void) {
  if (bpf_dynptr_check_size(16u) != 0) return 1;
  if (bpf_dynptr_check_size(16777215u) != 0) return 2;
  if (bpf_dynptr_check_size(16777216u) != -7) return 3;
  return 0;
}
