#include <stdint.h>
#include "multi_arith.h"
uint32_t hex_nibble(uint32_t c)
{
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return 0xffffffffu;
}
uint32_t hex_plus_one(uint32_t c) { return add_one(hex_nibble(c)); }
