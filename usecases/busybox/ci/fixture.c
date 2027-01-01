/* A freestanding syscall wrapper and an immutable command table. */
__attribute__((noinline))
long transfer(long fd, const char *buf, long len)
{
    long result;
    __asm__ volatile ("syscall" : "=a"(result)
                      : "a"(1L), "D"(fd), "S"(buf), "d"(len)
                      : "rcx", "r11", "memory");
    return result;
}

long send_byte(const char *buf) { return transfer(1, buf, 1); }
long skip_byte(const char *buf) { return 0; }

static long (*const commands[])(const char *) = {send_byte, skip_byte};

long dispatch(unsigned index, const char *buf)
{
    if (index >= sizeof(commands) / sizeof(commands[0]))
        return -1;
    return commands[index](buf);
}
