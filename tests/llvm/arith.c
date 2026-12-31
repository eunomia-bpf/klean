#include <stdint.h>
struct pt { uint32_t x; uint32_t y; };
uint32_t add_u32(uint32_t a, uint32_t b) { return a + b; }
uint32_t sub_u32(uint32_t a, uint32_t b) { return a - b; }
uint32_t mul_u32(uint32_t a, uint32_t b) { return a * b; }
uint32_t bits(uint32_t v) { return (v & 0xF) | ((v >> 4) & 0xF0); }
uint32_t clamp_u32(uint32_t v, uint32_t hi) { return v > hi ? hi : v; }
uint64_t trip(uint64_t n) { uint64_t s = 0; for (uint64_t i = 0; i < n; i++) s += i; return s; }
uint32_t sw(uint32_t x) { switch (x) { case 0: return 10; case 1: return 20; default: return 30; } }
uint32_t field_sum(struct pt *p) { return p->x + p->y; }
uint32_t arr_sum(const uint32_t *a, uint32_t i) { return a[i] + a[i+1]; }
