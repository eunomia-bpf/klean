/* Small, unlinked inputs for section, call and signature extraction. */
struct miscdevice;
extern struct miscdevice device;
extern int misc_register(struct miscdevice *);
extern void misc_deregister(struct miscdevice *);

__attribute__((section(".init.text"))) int init_module(void)
{
    return misc_register(&device);
}

__attribute__((section(".exit.text"))) void cleanup_module(void)
{
#ifndef BROKEN
    misc_deregister(&device);
#endif
}

unsigned previous(unsigned x)
{
    return x + 1;
}

unsigned replacement(unsigned x)
{
#ifdef BROKEN
    return x + 2;
#else
    return 1 + x;
#endif
}

struct task_struct;
extern struct task_struct *bpf_task_acquire(struct task_struct *);
extern void bpf_task_release(struct task_struct *);

void use_task(struct task_struct *input)
{
    struct task_struct *task = bpf_task_acquire(input);
    if (task) {
#ifdef BROKEN
        bpf_task_release(input);
#else
        bpf_task_release(task);
#endif
    }
}
