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
