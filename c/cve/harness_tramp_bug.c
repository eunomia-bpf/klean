#include <stdint.h>
/* Invariant harness: a linked program must keep a trampoline reference
 * (`refs >= progs + 1`; one base reference plus one per link). */
struct tramp { int refs; int progs; };
void tr_init(struct tramp *t);
void tr_get(struct tramp *t);
int tr_link(struct tramp *t);
int tr_unlink(struct tramp *t);
int main(void)
{
  struct tramp t;
  tr_init(&t);
  tr_link(&t);
  tr_link(&t);                 /* refs 3, progs 2 (base + 2 links) */
  tr_unlink(&t);               /* buggy: drops the link ref twice */
  if (t.refs < t.progs + 1) return 1;  /* invariant broken: refs 1 < 2 */
  return 0;
}
