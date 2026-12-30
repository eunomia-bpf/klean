/* Compiled-C falsification harness for bounds.c. */
int clamp_nonneg(int x);
int slot_ok(int idx, int len);

int main(void) {
  if (clamp_nonneg(-3) != 0) return 1;
  if (clamp_nonneg(7) != 7) return 2;
  if (slot_ok(2, 4) != 1) return 3;
  if (slot_ok(4, 4) != 0) return 4;   /* the bug: out-of-range index accepted */
  if (slot_ok(-1, 4) != 0) return 5;
  return 0;
}
