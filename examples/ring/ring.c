#include "ring.h"

int main(void)
{
    if (ring_count(0, 0, 15) != 0) return 1;
    if (ring_count(15, 0, 15) != 15) return 2;
    if (ring_count(2, 14, 15) != 4) return 3;
    if (ring_count(1, UINT32_MAX, 15) != 2) return 4;
    return 0;
}
