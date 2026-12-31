#include <stdint.h>
/* Signed overflow is UB; with nsw the IR add carries the flag. */
int32_t ov(int32_t a, int32_t b) { return a + b; }
uint32_t nv(uint32_t a, uint32_t b) { return a + b; }
