extern void __lock(volatile int *);
extern void __unlock(volatile int *);

void paired(volatile int *p)
{
    __lock(p);
    __unlock(p);
}

void missing_release(volatile int *p)
{
    __lock(p);
}

unsigned read_byte(const unsigned char *p)
{
    return *p;
}

void clear_byte(unsigned char *p)
{
    *p = 0;
}

void copy_byte(unsigned char *dst, const unsigned char *src)
{
    *dst = *src;
}

unsigned read_swapped(const unsigned *p)
{
    return __builtin_bswap32(*p);
}

void store_count(unsigned *dst, const unsigned *src)
{
    *dst = __builtin_popcount(*src);
}

unsigned read_after_write(volatile unsigned *dst, const volatile unsigned *src, unsigned x)
{
    *dst = __builtin_bswap32(x);
    return *src;
}

long service(long number)
{
    long result;
    __asm__ volatile ("syscall" : "=a"(result) : "a"(number) : "rcx", "r11", "memory");
    return result;
}

void hint(void)
{
    __asm__ volatile ("nop");
}

unsigned long thread_word(void)
{
    unsigned long word;
    __asm__ ("mov %%fs:0,%0" : "=r"(word));
    return word;
}

unsigned low_count(unsigned x)
{
    return x & 7;
}

unsigned high_count(unsigned x)
{
    return (x & 7) + 24;
}

unsigned past_count(unsigned x)
{
    return (x & 7) + 25;
}

void local_shift(unsigned x, unsigned y, volatile unsigned *out)
{
    if ((x >> (y & 31)) == 42)
        *out = x;
}
