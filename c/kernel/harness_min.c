/* Compiled-C harness for c/kernel/min_ul.c. */
typedef unsigned long ulong;
ulong min_ul(ulong a, ulong b);
int main(void) {
  if (min_ul(8UL, 4UL) != 4UL) return 1;
  if (min_ul(3UL, 3UL) != 3UL) return 2;
  if (min_ul(12UL, 9UL) != 9UL) return 3;
  if (min_ul(0x8000000000000000UL, 7UL) != 7UL) return 4;
  if (min_ul(0x8000000000000000UL, 0xffffffffffffffffUL) != 0x8000000000000000UL) return 5;
  return 0;
}
