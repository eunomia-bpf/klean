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
