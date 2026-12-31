#include <stdint.h>
#include "multi_arith.h"
uint32_t add_u32(uint32_t a, uint32_t b) { return a + b; }
uint32_t add_one(uint32_t x) { return add_u32(x, 1u); }
