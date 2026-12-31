extern void reserve_slot(void);
extern void write_slot(int);
extern void publish_slot(void);
extern void notify_reader(void);

void enqueue(int value)
{
    reserve_slot();
    write_slot(value);
    __asm__ volatile ("" ::: "memory");
    publish_slot();
    notify_reader();
}

void begin_write(int value)
{
    reserve_slot();
    write_slot(value);
}

void finish_write(void)
{
    publish_slot();
    notify_reader();
}
