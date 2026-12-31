#ifdef __KERNEL__
#include <linux/spinlock.h>
#include <linux/sched.h>
#else
typedef struct raw_spinlock raw_spinlock_t;
typedef struct spinlock spinlock_t;
extern void _raw_spin_lock(void *);
extern void _raw_spin_unlock(void *);
extern void rt_spin_lock(void *);
extern void rt_spin_unlock(void *);
extern void schedule(void);
#define raw_spin_lock _raw_spin_lock
#define raw_spin_unlock _raw_spin_unlock
#ifdef CONFIG_PREEMPT_RT
#define spin_lock rt_spin_lock
#define spin_unlock rt_spin_unlock
#else
#define spin_lock raw_spin_lock
#define spin_unlock raw_spin_unlock
#endif
#define local_irq_disable() __asm__ volatile("cli" ::: "memory")
#define local_irq_enable() __asm__ volatile("sti" ::: "memory")
#endif

void spin_then_raw(raw_spinlock_t *raw, spinlock_t *plain)
{
    spin_lock(plain);
    raw_spin_lock(raw);
    raw_spin_unlock(raw);
    spin_unlock(plain);
}

void raw_then_spin(raw_spinlock_t *raw, spinlock_t *plain)
{
    raw_spin_lock(raw);
    spin_lock(plain);
    spin_unlock(plain);
    raw_spin_unlock(raw);
}

void irq_then_spin(spinlock_t *plain)
{
    local_irq_disable();
    spin_lock(plain);
    spin_unlock(plain);
    local_irq_enable();
}

void raw_sleep(raw_spinlock_t *raw)
{
    raw_spin_lock(raw);
    schedule();
    raw_spin_unlock(raw);
}
