#include <stdint.h>
/* Model of the kernel `bpf_wq` async callback reference discipline
 * (`__bpf_async_init`, `bpf_wq_start`, `bpf_async_refcount_put` in
 * kernel/bpf/helpers.c): the owner reference is 1, starting work takes a
 * reference only while the count is nonzero, and freeing the map drops the
 * owner reference. The object is released only when the count reaches 0. */
struct wq_obj {
  int refcnt;
  int pending;
};
static int refcount_inc_not_zero(struct wq_obj *o)
{
  if (o->refcnt == 0)
    return 0;
  o->refcnt++;
  return 1;
}
static void refcount_dec(struct wq_obj *o)
{
  if (o->refcnt > 0)
    o->refcnt--;
}
int wq_init(struct wq_obj *o)
{
  o->refcnt = 1;
  o->pending = 0;
  return 0;
}
int wq_start(struct wq_obj *o)
{
  if (!refcount_inc_not_zero(o))
    return -2;
  o->pending++;
  return 0;
}
void wq_complete(struct wq_obj *o)
{
  if (o->pending > 0)
    o->pending--;
  refcount_dec(o);
}
void wq_free_owner(struct wq_obj *o)
{
  refcount_dec(o);
}
/* Safe predicate: a live object with pending work still holds a reference. */
int wq_alive(struct wq_obj *o)
{
  return o->refcnt > 0;
}
int main(void)
{
  struct wq_obj o;
  wq_init(&o);
  wq_start(&o);
  wq_free_owner(&o);
  /* pending callback: the reference taken by start keeps the object live */
  if (!wq_alive(&o)) return 1;
  wq_complete(&o);
  if (wq_alive(&o)) return 2;
  return 0;
}
