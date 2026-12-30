#include <stdint.h>
struct wq_obj { int refcnt; int pending; };
int wq_init(struct wq_obj *o);
int wq_start(struct wq_obj *o);
void wq_complete(struct wq_obj *o);
void wq_free_owner(struct wq_obj *o);
int wq_alive(struct wq_obj *o);
int main(void)
{
  struct wq_obj o;
  if (wq_init(&o) != 0 || o.refcnt != 1) return 1;
  if (wq_start(&o) != 0 || o.refcnt != 2 || o.pending != 1) return 2;
  wq_free_owner(&o);
  if (!wq_alive(&o)) return 3;         /* pending work keeps a ref */
  wq_complete(&o);
  if (wq_alive(&o) || o.pending != 0) return 4;  /* freed after last ref */
  if (wq_start(&o) != -2) return 5;    /* no start on freed object */
  struct wq_obj p;
  wq_init(&p);
  if (wq_start(&p) != 0) return 6;
  wq_complete(&p); wq_complete(&p);
  if (wq_alive(&p)) return 7;
  return 0;
}
