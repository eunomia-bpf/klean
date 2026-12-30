/* Compiled-C falsification harness for ring.c. */
unsigned int mask_slot(unsigned int idx, unsigned int mask);

int main(void) {
  if (mask_slot(7u, 15u) != 7u) return 1;
  if (mask_slot(9u, 7u) != 1u) return 2;
  return 0;
}
