/* Unlinked contract fixtures; external primitive bodies are assumptions. */
struct raw_spinlock;
struct spinlock;
struct timer_list;
struct proc_dir_entry;
struct refcount_struct;
extern struct raw_spinlock lock;
extern struct refcount_struct reference;
extern struct spinlock plain;
extern void _raw_spin_lock(struct raw_spinlock *);
extern void _raw_spin_unlock(struct raw_spinlock *);
extern void rt_spin_lock(struct spinlock *);
extern void rt_spin_unlock(struct spinlock *);
extern void rcu_read_lock(void);
extern void rcu_read_unlock(void);
extern void refcount_inc(struct refcount_struct *);
extern void refcount_dec(struct refcount_struct *);
extern void schedule(void);
extern void proc_remove(struct proc_dir_entry *);
extern int timer_shutdown_sync(struct timer_list *);
extern void kfree(const void *);
extern struct proc_dir_entry *entry;
extern struct timer_list *timer;
extern void *label;
extern unsigned control, status;
extern void writel(unsigned, volatile void *);
extern unsigned readl(const volatile void *);

void callback(void)
{
    _raw_spin_lock(&lock);
    rcu_read_lock();
    refcount_inc(&reference);
#ifdef BROKEN_SLEEP
    schedule();
#endif
#ifndef BROKEN_REF
    refcount_dec(&reference);
#endif
    rcu_read_unlock();
#ifndef BROKEN_LEAK
    _raw_spin_unlock(&lock);
#endif
}

void teardown(void)
{
#ifdef BROKEN_ORDER
    timer_shutdown_sync(timer);
    proc_remove(entry);
#else
    proc_remove(entry);
#ifndef BROKEN_DRAIN
    timer_shutdown_sync(timer);
#endif
#endif
    writel(0, &control);
#ifdef BROKEN_REGISTER
    readl(&control);
#elif !defined(BROKEN_READBACK)
    readl(&status);
#endif
#ifdef BROKEN_REPOST
    writel(0, &control);
#endif
    kfree(label);
}

extern unsigned char descriptor, length_byte, doorbell;
extern void store_byte(unsigned char *, unsigned char);
extern void dma_wmb(void);
extern void writeb(unsigned char, volatile void *);

static inline __attribute__((always_inline)) void publish(unsigned x)
{
#ifdef BROKEN_DOORBELL
    unsigned char *reg = &descriptor;
#else
    unsigned char *reg = &doorbell;
#endif
    store_byte(&length_byte, 2);
    store_byte(&descriptor, 1);
    if (x == 0)
        dma_wmb();
#ifndef BROKEN_PUBLICATION
    dma_wmb();
#endif
#ifdef BROKEN_REWRITE
    if (x != 0)
        store_byte(&descriptor, 1);
#endif
    writeb(1, reg);
    if (x != 0) {
        store_byte(&descriptor, 1);
#ifndef BROKEN_FIELD
        store_byte(&length_byte, 2);
#endif
#ifndef BROKEN_SECOND_BARRIER
        dma_wmb();
#endif
        writeb(1, reg);
    }
}

unsigned previous_locked(unsigned x)
{
    _raw_spin_lock(&lock);
    x += 1;
    publish(x);
    _raw_spin_unlock(&lock);
    return x;
}

unsigned replacement_locked(unsigned x)
{
#ifdef BROKEN_PATCH_OBJECT
    extern struct raw_spinlock other_lock;
    _raw_spin_lock(&other_lock);
#else
    _raw_spin_lock(&lock);
#endif
#ifdef BROKEN_RESULT
    x += 2;
#else
    x += 1;
#endif
    publish(x);
#ifndef BROKEN_PATCH_LEAK
    _raw_spin_unlock(&lock);
#endif
    return x;
}

#ifdef CONFIG_PREEMPT_RT
#define plain_object plain
#define plain_lock rt_spin_lock
#define plain_unlock rt_spin_unlock
#define RT_BIT 4
#else
#define plain_object lock
#define plain_lock _raw_spin_lock
#define plain_unlock _raw_spin_unlock
#define RT_BIT 0
#endif
#ifdef CONFIG_SMP
#define SMP_BIT 2
#else
#define SMP_BIT 0
#endif
#ifdef CONFIG_BPF
#define BPF_BIT 1
#else
#define BPF_BIT 0
#endif

extern void write_completion(unsigned);
extern void publish_completion(void);

unsigned completion(unsigned n)
{
#ifdef BROKEN_IRQ_BYPASS
    unsigned initial = n;
#endif
#ifdef BROKEN_HANDOFF
    if (!n)
        return 0;
#endif
    while (n)
        write_completion(n--);
#ifdef BROKEN_IRQ_REGISTER
    readl(&control);
#elif defined(BROKEN_IRQ_BYPASS)
    if (initial)
        readl(&status);
#else
    readl(&status);
#endif
#ifdef BROKEN_IRQ_REPOST
    writel(0, &control);
#endif
    publish_completion();
#ifdef BROKEN_LATE_WRITE
    write_completion(n);
#endif
    return n;
}

void spin_sleep(void)
{
    plain_lock(&plain_object);
    schedule();
    plain_unlock(&plain_object);
}

unsigned configuration(void)
{
    return RT_BIT + SMP_BIT + BPF_BIT;
}

extern unsigned char response;
extern void dma_rmb(void);
extern unsigned char load_byte(const unsigned char *);

unsigned receive(unsigned ready)
{
    unsigned value = 0;
    _raw_spin_lock(&lock);
    if (ready) {
#ifdef BROKEN_DIRECTION
        dma_wmb();
#elif !defined(BROKEN_LATE_BARRIER)
        dma_rmb();
#endif
#ifdef BROKEN_RESPONSE
        value = load_byte(&descriptor);
#else
        value = load_byte(&response);
#endif
#ifdef BROKEN_LATE_BARRIER
        dma_rmb();
#endif
    }
    _raw_spin_unlock(&lock);
    return value;
}
