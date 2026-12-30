#include <stdint.h>
/* Buggy variant: unlinking drops the program reference twice, freeing the
 * trampoline while another program remains linked. */
struct tramp { int refs; int progs; };
void tr_init(struct tramp *t) { t->refs = 1; t->progs = 0; }
void tr_get(struct tramp *t) { t->refs++; }
void tr_put(struct tramp *t) { if (t->refs > 0) t->refs--; }
int tr_link(struct tramp *t) { t->progs++; t->refs++; return 0; }
int tr_unlink(struct tramp *t)
{
  if (t->progs == 0) return -1;
  t->progs--;
  tr_put(t); tr_put(t);        /* extra put: base ref dropped too early */
  return 0;
}
int tr_freeable(struct tramp *t) { return t->refs == 0 && t->progs == 0; }
int main(void)
{
  struct tramp t;
  tr_init(&t);
  tr_link(&t); tr_link(&t);
  tr_unlink(&t);
  if (t.refs > 0 && t.progs > 0) return 1;   /* invariant: linked => live */
  return 0;
}
