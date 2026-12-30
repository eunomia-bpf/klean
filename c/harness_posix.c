/* Compiled-C falsification harness for posix.c (augmented with str_len). */
unsigned long str_len(const char *s);
int main(void) {
  if (str_len("abc") != 3UL) return 1;
  if (str_len("") != 0UL) return 2;
  return 0;
}
