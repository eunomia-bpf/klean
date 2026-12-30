#include <stdint.h>
uint32_t hex_digit(uint32_t c);
int main(void)
{
  if (hex_digit('0') != 0u) return 1;
  if (hex_digit('9') != 9u) return 2;
  if (hex_digit('a') != 10u) return 3;
  if (hex_digit('f') != 15u) return 4;
  if (hex_digit('A') != 10u) return 5;
  if (hex_digit('F') != 15u) return 6;
  if (hex_digit('g') != 0xffffffffu) return 7;
  if (hex_digit(':') != 0xffffffffu) return 8;
  if (hex_digit(0) != 0xffffffffu) return 9;
  if (hex_digit('7') + hex_digit('7') != 14u) return 10;
  return 0;
}
