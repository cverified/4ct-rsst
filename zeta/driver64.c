/* Test driver for the gcc build: zeta64.c with n and m from the command
   line, printing "status e bits". */

#include <stdio.h>
#include <stdlib.h>

static unsigned long mulhi(unsigned long x, unsigned long y)
{
  return (unsigned long)(((unsigned __int128)x * y) >> 64);
}

static unsigned long carry(unsigned long x, unsigned long y, unsigned long z)
{
  return (unsigned long)(((unsigned __int128)x + y + z) >> 64);
}

#define unsigned unsigned long
#define main zeta_main
#include "zeta64.c"
#undef main
#undef unsigned

int main(int argc, char **argv)
{
  int r;
  unsigned long i;
  if (argc > 2) {
    a[0] = strtoul(argv[1], 0, 10);
    a[1] = strtoul(argv[2], 0, 10);
  }
  r = zeta_main();
  printf("%d %lu ", r, a[2]);
  for (i = 0; i < a[1] && r == 0; i++)
    putchar('0' + (int)a[10 + i]);
  putchar('\n');
  return 0;
}
