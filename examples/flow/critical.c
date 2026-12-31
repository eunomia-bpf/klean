extern void spin_lock(void *);
extern void spin_unlock(void *);
extern void rcu_read_lock(void);
extern void rcu_read_unlock(void);
extern void schedule(void);

void update(void *lock, int *value, int delta)
{
    spin_lock(lock);
    if (delta)
        *value += delta;
    __asm__ volatile ("" ::: "memory");
    spin_unlock(lock);
}

void read_section(void)
{
    rcu_read_lock();
    rcu_read_unlock();
    schedule();
}
