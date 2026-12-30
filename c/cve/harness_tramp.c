#include <stdint.h>
struct tramp { int refs; int progs; };
void tr_init(struct tramp *t);
void tr_get(struct tramp *t);
void tr_put(struct tramp *t);
int tr_link(struct tramp *t);
int tr_unlink(struct tramp *t);
int tr_freeable(struct tramp *t);
int main(void)
{
  struct tramp t;
  tr_init(&t);
  if (t.refs != 1 || t.progs != 0) return 1;
  if (tr_link(&t) != 0 || t.progs != 1 || t.refs != 2) return 2;
  if (tr_link(&t) != 0 || t.progs != 2 || t.refs != 3) return 3;
  if (tr_freeable(&t)) return 4;
  tr_get(&t); tr_put(&t);                    /* lookup ref round-trip */
  if (t.refs != 3) return 5;
  if (tr_unlink(&t) != 0 || t.progs != 1 || t.refs != 2) return 6;
  if (tr_freeable(&t)) return 7;
  if (tr_unlink(&t) != 0 || t.progs != 0 || t.refs != 1) return 8;
  if (tr_freeable(&t)) return 9;             /* base reference alive */
  tr_put(&t);
  if (!tr_freeable(&t)) return 10;
  if (tr_unlink(&t) != -1) return 11;        /* no program to unlink */
  if (tr_link(&t) != -1) return 12;          /* freed trampoline cannot link */
  struct tramp u;
  tr_init(&u);
  tr_get(&u); tr_get(&u);
  tr_put(&u); tr_put(&u);
  if (tr_freeable(&u)) return 13;
  tr_put(&u);
  if (!tr_freeable(&u)) return 14;
  return 0;
}
