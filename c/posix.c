#include <stddef.h>
#include <string.h>
size_t str_len(const char *s) {
  return strlen(s);
}
int main(void) {
  return (int)str_len("abc");
}
