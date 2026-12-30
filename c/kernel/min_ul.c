#include <stdint.h>
typedef unsigned long ulong;
/* Extract of kernel/bpf/ringbuf.c `ringbuf_avail_data_sz`'s helper:
 * min over unsigned long (verbatim `min()` logic). */
ulong min_ul(ulong a, ulong b)
{
  return a < b ? a : b;
}
int main(void) {
  if (min_ul(8UL, 4UL) != 4UL) return 1;
  if (min_ul(3UL, 3UL) != 3UL) return 2;
  if (min_ul(12UL, 9UL) != 9UL) return 3;
  return 0;
}
