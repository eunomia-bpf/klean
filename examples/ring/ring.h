#ifndef RING_H
#define RING_H

#include <stdint.h>

/* Occupied slots in a power-of-two ring with one slot reserved.
 * Pass capacity - 1 as the mask. */
static inline uint32_t ring_count(uint32_t head, uint32_t tail, uint32_t mask)
{
    return (head - tail) & mask;
}

#endif
