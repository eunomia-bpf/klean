/* Bounds helpers for ring slots. */
int clamp_nonneg(int x) {
  if (x < 0) {
    return 0;
  }
  return x;
}

int slot_ok(int idx, int len) {
  int r = 0;
  if (idx >= 0) {
    if (idx < len) {
      r = 1;
    }
  }
  return r;
}

int main(void) {
  int a = clamp_nonneg(-3);
  int b = slot_ok(2, 4);
  if (a != 0) return 1;
  if (b != 1) return 2;
  return 0;
}
