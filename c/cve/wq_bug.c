#include <stdint.h>
/* Buggy variant: `start` does not take a reference for the pending callback,
 * so dropping the owner reference frees the object while work is pending. */
struct wq_obj {
  int refcnt;
  int pending;
};
int wq_init(struct wq_obj *o) { o->refcnt = 1; o->pending = 0; return 0; }
int wq_start(struct wq_obj *o)
{
  if (o->refcnt == 0) return -2;
  o->pending++;          /* missing o->refcnt++ */
  return 0;
}
void wq_complete(struct wq_obj *o)
{
  if (o->pending > 0) o->pending--;
  if (o->refcnt > 0) o->refcnt--;
}
void wq_free_owner(struct wq_obj *o)
{
  if (o->refcnt > 0) o->refcnt--;
}
int wq_alive(struct wq_obj *o) { return o->refcnt > 0; }
int main(void)
{
  struct wq_obj o;
  wq_init(&o);
  wq_start(&o);
  wq_free_owner(&o);
  if (!wq_alive(&o)) return 1;
  wq_complete(&o);
  return 0;
}
