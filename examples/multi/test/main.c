#include <stdint.h>
#include "multi_arith.h"
uint32_t hex_nibble(uint32_t c);
uint32_t hex_plus_one(uint32_t c);
int main(void)
{
  if (add_u32(2u, 3u) != 5u) return 1;
  if (add_one(41u) != 42u) return 2;
  if (hex_nibble('7') != 7u) return 3;
  if (hex_nibble('b') != 11u) return 4;
  if (hex_nibble('G') != 0xffffffffu) return 5;
  if (hex_plus_one('c') != 13u) return 6;
  return 0;
}
