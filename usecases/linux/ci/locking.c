extern void spin_lock(void *);
extern void spin_unlock(void *);

unsigned bump(void *lock, unsigned *counter)
{
    spin_lock(lock);
    unsigned old = __atomic_fetch_add(counter, 1, __ATOMIC_RELAXED);
    spin_unlock(lock);
    return old;
}

#ifdef CONFIG_LOCK_TESTS
extern void rcu_read_lock(void);
extern void rcu_read_unlock(void);
extern void schedule(void);

void sleep_in_rcu(void)
{
    rcu_read_lock();
    schedule();
    rcu_read_unlock();
}

void double_release(void *lock)
{
    spin_lock(lock);
    spin_unlock(lock);
    spin_unlock(lock);
}
#endif
