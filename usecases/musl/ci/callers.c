extern unsigned read_byte(const unsigned char *);
extern void clear_byte(unsigned char *);

unsigned forwarded(const unsigned char *p)
{
    return read_byte(p);
}

unsigned read_clear(unsigned char *p)
{
    unsigned before = read_byte(p);
    clear_byte(p);
    return before;
}

unsigned clear_read(unsigned char *p)
{
    clear_byte(p);
    return read_byte(p);
}

extern unsigned low_count(unsigned);
extern unsigned high_count(unsigned);
extern unsigned past_count(unsigned);

static unsigned (*const counts[])(unsigned) = {low_count, high_count};
static unsigned (*const wide_counts[])(unsigned) = {low_count, past_count};

void direct_shift(unsigned x, unsigned y, volatile unsigned *out)
{
    if ((x >> low_count(y)) == 42)
        *out = x;
}

void indirect_shift(unsigned x, unsigned y, volatile unsigned *out)
{
    if ((x >> counts[y & 1](y)) == 42)
        *out = x;
}

void wide_shift(unsigned x, unsigned y, volatile unsigned *out)
{
    if ((x >> wide_counts[y & 1](y)) == 42)
        *out = x;
}
