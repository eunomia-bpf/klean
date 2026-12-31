// SPDX-License-Identifier: GPL-2.0
#include <linux/delay.h>
#include <linux/fs.h>
#include <linux/ioctl.h>
#include <linux/module.h>
#include <linux/proc_fs.h>
#include <linux/reboot.h>
#include <linux/rcupdate.h>
#include <linux/slab.h>
#include <linux/timer.h>

static DEFINE_SPINLOCK(snapshot_lock);
static struct proc_dir_entry *entry;
static char *label;
static u32 reads;
static dev_t number;
static struct timer_list reset_timer;

static void reset_count(struct timer_list *timer)
{
	unsigned long flags;

	spin_lock_irqsave(&snapshot_lock, flags);
	reads = 0;
	spin_unlock_irqrestore(&snapshot_lock, flags);
}

static int on_reboot(struct notifier_block *nb, unsigned long event, void *data)
{
	reset_count(&reset_timer);
	return NOTIFY_DONE;
}

static struct notifier_block reboot_hook = {
	.notifier_call = on_reboot,
};

struct snapshot {
	u32 tag;
	u32 sequence;
};

static noinline void settle(void)
{
	msleep(1);
}

#define SNAPSHOT_GET _IOR('s', 1, struct snapshot)

static long snapshot_ioctl(struct file *file, unsigned int cmd, void *buf)
{
	struct snapshot *value = buf;
	unsigned long flags;

	rcu_read_lock();
	spin_lock_irqsave(&snapshot_lock, flags);
	value->tag = label[0];
	value->sequence = ++reads;
#ifdef TEST_SLEEP
	settle();
#endif
	spin_unlock_irqrestore(&snapshot_lock, flags);
	rcu_read_unlock();
#ifndef TEST_SLEEP
	settle();
#endif
	return 0;
}

static const struct proc_ioctl_arg commands[] = {
	PROC_IOCTL_IOC(SNAPSHOT_GET),
};

static const struct proc_ops snapshot_ops = {
	.proc_lseek = noop_llseek,
	.proc_ioctl_buf = snapshot_ioctl,
	.proc_ioctl_args = commands,
	.proc_nr_ioctl_args = ARRAY_SIZE(commands),
};

static int __init snapshot_init(void)
{
	int err;

	label = kstrdup("snapshot", GFP_KERNEL);
	if (!label)
		return -ENOMEM;
	err = alloc_chrdev_region(&number, 0, 1, "snapshot");
	if (err)
		goto free_label;
	timer_setup(&reset_timer, reset_count, 0);
	mod_timer(&reset_timer, jiffies + HZ);
	err = register_reboot_notifier(&reboot_hook);
	if (err)
		goto stop_timer;
	entry = proc_create("snapshot", 0444, NULL, &snapshot_ops);
	if (entry)
		return 0;
	err = -ENOMEM;
	unregister_reboot_notifier(&reboot_hook);
stop_timer:
	timer_shutdown_sync(&reset_timer);
	unregister_chrdev_region(number, 1);
free_label:
	kfree(label);
	return err;
}

static void __exit snapshot_exit(void)
{
	proc_remove(entry);
	unregister_reboot_notifier(&reboot_hook);
	timer_shutdown_sync(&reset_timer);
	unregister_chrdev_region(number, 1);
#ifndef TEST_LEAK
	kfree(label);
#endif
}

module_init(snapshot_init);
module_exit(snapshot_exit);
MODULE_LICENSE("GPL");
