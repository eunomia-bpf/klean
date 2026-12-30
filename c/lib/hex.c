#include <stdint.h>
typedef uint32_t u32;
/* Standalone non-kernel example: hexadecimal digit parser (returns 0..15, or
 * 0xffffffff for non-digits). */
u32 hex_digit(u32 c)
{
  if (c >= '0' && c <= '9')
    return c - '0';
  if (c >= 'a' && c <= 'f')
    return c - 'a' + 10;
  if (c >= 'A' && c <= 'F')
    return c - 'A' + 10;
  return 0xffffffffu;
}
int main(void)
{
  return hex_digit('7') != 7u || hex_digit('b') != 11u || hex_digit('G') != 0xffffffffu;
}
