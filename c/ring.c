/* Standalone bounds helper module: masked slot index and ring occupancy. */
int slot_ok(int idx, int len) {
  if (idx < 0) {
    return 0;
  }
  if (idx >= len) {
    return 0;
  }
  return 1;
}

unsigned int mask_slot(unsigned int idx, unsigned int mask) {
  return idx & mask;
}

int main(void) {
  int ok = slot_ok(2, 4);
  unsigned int m = mask_slot(7u, 15u);
  if (ok != 1) return 1;
  if (m != 7u) return 2;
  return 0;
}
