#include <stdint.h>
#include <stdio.h>
struct pt { uint32_t x; uint32_t y; };
uint32_t add_u32(uint32_t, uint32_t); uint32_t sub_u32(uint32_t, uint32_t);
uint32_t mul_u32(uint32_t, uint32_t); uint32_t bits(uint32_t);
uint32_t clamp_u32(uint32_t, uint32_t); uint64_t trip(uint64_t); uint32_t sw(uint32_t);
uint32_t field_sum(struct pt *); uint32_t arr_sum(const uint32_t *, uint32_t);
int main(void) {
  struct pt p = {7, 9}; uint32_t a[3] = {4, 5, 6};
  printf("add %u\n", add_u32(2, 3));
  printf("add %u\n", add_u32(4000000000u, 3000000000u));
  printf("sub %u\n", sub_u32(2, 3));
  printf("mul %u\n", mul_u32(6, 7));
  printf("bits %u\n", bits(0xAB));
  printf("clamp %u %u\n", clamp_u32(5, 3), clamp_u32(2, 3));
  printf("trip %llu %llu\n", (unsigned long long)trip(0), (unsigned long long)trip(6));
  printf("sw %u %u %u\n", sw(0), sw(1), sw(7));
  printf("field %u\n", field_sum(&p));
  printf("arr %u %u\n", arr_sum(a, 0), arr_sum(a, 1));
  return 0;
}
