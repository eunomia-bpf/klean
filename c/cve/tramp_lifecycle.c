#include <stdint.h>
/* Model of the kernel `bpf_trampoline` attach/detach reference count
 * (`bpf_trampoline_get`, `bpf_trampoline_put`, `__bpf_trampoline_link_prog`
 * and `bpf_trampoline_unlink_prog` in kernel/bpf/trampoline.c): a trampoline
 * holds one base reference and each linked program holds one. Unlinking a
 * program drops its reference; the trampoline is freed at zero references with
 * no linked program. */
struct tramp {
  int refs;
  int progs;
};
void tr_init(struct tramp *t)
{
  t->refs = 1;
  t->progs = 0;
}
void tr_get(struct tramp *t)
{
  t->refs++;
}
void tr_put(struct tramp *t)
{
  if (t->refs > 0)
    t->refs--;
}
int tr_link(struct tramp *t)
{
  if (t->refs == 0)
    return -1;
  t->progs++;
  t->refs++;
  return 0;
}
int tr_unlink(struct tramp *t)
{
  if (t->progs == 0)
    return -1;
  t->progs--;
  tr_put(t);
  return 0;
}
/* A trampoline is freed only when no program is linked and refs == 0. */
int tr_freeable(struct tramp *t)
{
  return t->refs == 0 && t->progs == 0;
}
int main(void)
{
  struct tramp t;
  tr_init(&t);
  if (tr_link(&t) != 0) return 1;        /* refs 2: base + program */
  tr_put(&t);                             /* release a lookup ref: refs 1 */
  if (tr_freeable(&t)) return 2;          /* program still linked */
  if (tr_unlink(&t) != 0) return 3;
  if (!tr_freeable(&t)) return 4;         /* last program ref dropped */
  return 0;
}
