#ifdef __KERNEL__
#include <linux/spinlock.h>
#include <linux/sched.h>
#else
typedef struct raw_spinlock raw_spinlock_t;
typedef struct spinlock spinlock_t;
extern void _raw_spin_lock(void *);
extern void _raw_spin_unlock(void *);
extern void _raw_spin_lock_irq(void *);
extern void _raw_spin_unlock_irq(void *);
extern unsigned long _raw_spin_lock_irqsave(void *);
extern void _raw_spin_unlock_irqrestore(void *, unsigned long);
extern void rt_spin_lock(void *);
extern void rt_spin_unlock(void *);
extern void schedule(void);
extern void migrate_disable(void);
extern void migrate_enable(void);
extern int _raw_spin_trylock(void *);
extern int rt_spin_trylock(void *);
#define raw_spin_lock _raw_spin_lock
#define raw_spin_unlock _raw_spin_unlock
#define raw_spin_lock_irq _raw_spin_lock_irq
#define raw_spin_unlock_irq _raw_spin_unlock_irq
#define raw_spin_lock_irqsave(lock, flags) ((flags) = _raw_spin_lock_irqsave(lock))
#define raw_spin_unlock_irqrestore _raw_spin_unlock_irqrestore

static inline int try_save(void *lock, unsigned long *flags)
{
    __asm__ volatile("# __raw_save_flags\n\tpushf ; pop %0" : "=r" (*flags) :: "memory");
    __asm__ volatile("cli" ::: "memory");
    if (_raw_spin_trylock(lock))
        return 1;
    if (*flags & 512)
        __asm__ volatile("sti" ::: "memory");
    return 0;
}

#define raw_spin_trylock_irqsave(lock, flags) try_save(lock, &(flags))
#ifdef CONFIG_PREEMPT_RT
#define spin_trylock_irqsave(lock, flags) ((flags) = 0, rt_spin_trylock(lock))
#define spin_lock rt_spin_lock
#define spin_unlock rt_spin_unlock
#define spin_lock_irq rt_spin_lock
#define spin_unlock_irq rt_spin_unlock
#define spin_lock_irqsave(lock, flags) ((flags) = 0, rt_spin_lock(lock))
#define spin_unlock_irqrestore(lock, flags) ((void)(flags), rt_spin_unlock(lock))
#else
#define spin_trylock_irqsave raw_spin_trylock_irqsave
#define spin_lock raw_spin_lock
#define spin_unlock raw_spin_unlock
#define spin_lock_irq raw_spin_lock_irq
#define spin_unlock_irq raw_spin_unlock_irq
#define spin_lock_irqsave raw_spin_lock_irqsave
#define spin_unlock_irqrestore raw_spin_unlock_irqrestore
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

/* A nonblocking operation whose caller must mask hard interrupts. */
extern void requires_irqs_disabled(void);

void raw_irqsave_guard(raw_spinlock_t *raw)
{
    unsigned long flags;

    raw_spin_lock_irqsave(raw, flags);
    requires_irqs_disabled();
    raw_spin_unlock_irqrestore(raw, flags);
}

void spin_irqsave_guard(spinlock_t *plain)
{
    unsigned long flags;

    spin_lock_irqsave(plain, flags);
    requires_irqs_disabled();
    spin_unlock_irqrestore(plain, flags);
}

void spin_then_raw_irqsave(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long flags;

    spin_lock(plain);
    raw_spin_lock_irqsave(raw, flags);
    requires_irqs_disabled();
    raw_spin_unlock_irqrestore(raw, flags);
    spin_unlock(plain);
}

void raw_irqsave_then_spin(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long flags;

    raw_spin_lock_irqsave(raw, flags);
    spin_lock(plain);
    spin_unlock(plain);
    raw_spin_unlock_irqrestore(raw, flags);
}

void spin_irqsave_then_raw_irqsave(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long outer, inner;

    spin_lock_irqsave(plain, outer);
    raw_spin_lock_irqsave(raw, inner);
    requires_irqs_disabled();
    raw_spin_unlock_irqrestore(raw, inner);
    requires_irqs_disabled();
    spin_unlock_irqrestore(plain, outer);
}

void irq_then_raw_irqsave(raw_spinlock_t *raw)
{
    unsigned long flags;

    local_irq_disable();
    raw_spin_lock_irqsave(raw, flags);
    raw_spin_unlock_irqrestore(raw, flags);
    requires_irqs_disabled();
    local_irq_enable();
    schedule();
}

void spin_after_raw_irqrestore(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long flags;

    local_irq_disable();
    raw_spin_lock_irqsave(raw, flags);
    raw_spin_unlock_irqrestore(raw, flags);
    spin_lock(plain);
    spin_unlock(plain);
    local_irq_enable();
}

void raw_irq_guard(raw_spinlock_t *raw)
{
    raw_spin_lock_irq(raw);
    requires_irqs_disabled();
    raw_spin_unlock_irq(raw);
}

void spin_irq_guard(spinlock_t *plain)
{
    spin_lock_irq(plain);
    requires_irqs_disabled();
    spin_unlock_irq(plain);
}

void raw_try_guard(raw_spinlock_t *raw)
{
    unsigned long flags;

    if (raw_spin_trylock_irqsave(raw, flags)) {
        requires_irqs_disabled();
        raw_spin_unlock_irqrestore(raw, flags);
    }
}

void spin_try_guard(spinlock_t *plain)
{
    unsigned long flags;

    if (spin_trylock_irqsave(plain, flags)) {
        requires_irqs_disabled();
        spin_unlock_irqrestore(plain, flags);
    }
}

#ifdef __KERNEL__
DECLARE_PER_CPU(unsigned long, probe_slot);
#else
extern unsigned long probe_slot;
#ifdef CONFIG_SMP
extern unsigned long this_cpu_off;
static inline unsigned long *slot_ptr(unsigned long *base)
{
    unsigned long offset;

    __asm__("movq %%gs:%1, %0" : "=r" (offset) : "m" (this_cpu_off));
    return (unsigned long *)((unsigned long)base + offset);
}
#define this_cpu_ptr(ptr) slot_ptr(ptr)
#else
#define this_cpu_ptr(ptr) (ptr)
#endif
#endif

/* The argument must still name the current CPU's slot. */
extern void use_cpu_slot(unsigned long *slot);

void raw_cpu_slot(raw_spinlock_t *raw)
{
    raw_spin_lock(raw);
    use_cpu_slot(this_cpu_ptr(&probe_slot));
    raw_spin_unlock(raw);
}

void spin_cpu_slot(spinlock_t *plain)
{
    spin_lock(plain);
    use_cpu_slot(this_cpu_ptr(&probe_slot));
    spin_unlock(plain);
}

void nested_cpu_slot(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    spin_lock(plain);
    raw_spin_lock(raw);
    slot = this_cpu_ptr(&probe_slot);
    raw_spin_unlock(raw);
    use_cpu_slot(slot);
    spin_unlock(plain);
}

void relock_cpu_slot(spinlock_t *plain)
{
    unsigned long *slot;

    spin_lock(plain);
    slot = this_cpu_ptr(&probe_slot);
    spin_unlock(plain);
    spin_lock(plain);
    use_cpu_slot(slot);
    spin_unlock(plain);
}

void refresh_cpu_slot(spinlock_t *plain)
{
    spin_lock(plain);
    spin_unlock(plain);
    spin_lock(plain);
    use_cpu_slot(this_cpu_ptr(&probe_slot));
    spin_unlock(plain);
}

/* Keep the pointer across a change of lock, with or without overlap. */
void raw_to_spin_overlap(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    raw_spin_lock(raw);
    slot = this_cpu_ptr(&probe_slot);
    spin_lock(plain);
    raw_spin_unlock(raw);
    use_cpu_slot(slot);
    spin_unlock(plain);
}

void raw_to_spin_gap(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    raw_spin_lock(raw);
    slot = this_cpu_ptr(&probe_slot);
    raw_spin_unlock(raw);
    spin_lock(plain);
    use_cpu_slot(slot);
    spin_unlock(plain);
}

void spin_to_raw_overlap(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    spin_lock(plain);
    slot = this_cpu_ptr(&probe_slot);
    raw_spin_lock(raw);
    spin_unlock(plain);
    use_cpu_slot(slot);
    raw_spin_unlock(raw);
}

void spin_to_raw_gap(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    spin_lock(plain);
    slot = this_cpu_ptr(&probe_slot);
    spin_unlock(plain);
    raw_spin_lock(raw);
    use_cpu_slot(slot);
    raw_spin_unlock(raw);
}

void raw_to_spin_refresh(raw_spinlock_t *raw, spinlock_t *plain)
{
    raw_spin_lock(raw);
    raw_spin_unlock(raw);
    spin_lock(plain);
    use_cpu_slot(this_cpu_ptr(&probe_slot));
    spin_unlock(plain);
}

/* Keep the original slot while switching locks without holding both. */
void raw_to_spin_pinned(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    raw_spin_lock(raw);
    slot = this_cpu_ptr(&probe_slot);
    migrate_disable();
    raw_spin_unlock(raw);
    spin_lock(plain);
    migrate_enable();
    use_cpu_slot(slot);
    spin_unlock(plain);
}

void raw_to_spin_late_disable(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    raw_spin_lock(raw);
    slot = this_cpu_ptr(&probe_slot);
    raw_spin_unlock(raw);
    migrate_disable();
    spin_lock(plain);
    migrate_enable();
    use_cpu_slot(slot);
    spin_unlock(plain);
}

void raw_to_spin_early_enable(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    raw_spin_lock(raw);
    slot = this_cpu_ptr(&probe_slot);
    migrate_disable();
    raw_spin_unlock(raw);
    migrate_enable();
    spin_lock(plain);
    use_cpu_slot(slot);
    spin_unlock(plain);
}

void raw_to_spin_pinned_overlap(raw_spinlock_t *raw, spinlock_t *plain)
{
    unsigned long *slot;

    raw_spin_lock(raw);
    slot = this_cpu_ptr(&probe_slot);
    migrate_disable();
    spin_lock(plain);
    raw_spin_unlock(raw);
    migrate_enable();
    use_cpu_slot(slot);
    spin_unlock(plain);
}
