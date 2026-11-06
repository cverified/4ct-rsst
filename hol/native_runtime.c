/* The runtime of the programs that hol/native.ml generates from equations
   (C subset, 64-bit words; compiled by tools/cc.py together with the
   generated code, which supplies the array a).  The names G_... are
   replaced by indices in a[0 .. 63] (main moves the input up by 64 words
   first; the indices are in reach of an immediate offset of ldr/str), the
   global variables: G_HP heap
   pointer, G_LIM end of the current semispace, G_IP input position, G_SP
   and G_SSMAX top and high-water mark of the frame stack, G_GCLIM heap
   pointer that triggers a collection, G_SPACE and G_OTHER the starts of
   the two semispaces, G_SEMI their size, G_ARGS extra arguments) and by
   constants (G_SSBASE and G_SSEND, the frame stack).

   Values (one word):
     4n + 1            a number n < 2^62 (also F = 0, T = 1 and the
                       constructors without arguments, by their index)
     4p                a block at a[p]:
       header 2L + 1   a number >= 2^62 with L limbs a[p + 1 .. p + L]
                       (least significant first, the top one not 0)
       header 2^33 k + 2n
                       constructor k with n fields a[p + 1 .. p + n]
                       (a pair is k = 0, n = 2)
       header 2^33 k + 2^32 + 2n
                       a closure (k its kind, n captured values)
   Garbage collection: copying (Cheney), between two semispaces.  The
   roots are the frames of the generated functions (frame stack
   [G_SSBASE, G_SSEND)), which keep every value live across a call in a
   slot a[fp + i]; the other values are C variables, saved in slots around
   the call of r_gc.  The collection runs only at the safe points of the
   generated code (function entry or loop head, and after each call), when
   a[G_HP] > a[G_GCLIM], so the
   runtime functions, which hold values in C variables, never see one.
   They allocate within the margin between G_GCLIM and G_LIM.  Every
   block has at least 2 words: a forwarded block gets the header 0 and the
   new value in its second word.  Slots above G_SP are 0 after a
   collection (up to the high-water mark), so a slot not written since is
   0 or a value made after it.
   Errors halt at once: 1 no equation matches, 2 out of memory, 3 bad
   closure or equality of functions, 5 bad input (98, stack overflow,
   comes from cc.py). */

unsigned r_alloc(unsigned n)
{
  unsigned p;
  p = a[G_HP];
  if (n > a[G_LIM] - p)
    halt(2);
  a[G_HP] = p + n;
  return p;
}

/* fresh memory is not 0 (old objects of the semispace) */

unsigned r_allocz(unsigned n)
{
  unsigned p, i;
  p = r_alloc(n);
  for (i = 0; i < n; i++)
    a[p + i] = 0;
  return p;
}

/* the size of the block at a[p] */

unsigned r_size(unsigned p)
{
  unsigned h, n;
  h = a[p];
  if ((h & 1) != 0)
    n = (h >> 1) + 1;
  else
    n = ((h >> 1) & 2147483647) + 1;
  if (n < 2)
    return 2;
  return n;
}

/* the new value of v (copied to the top of the new semispace) */

unsigned r_fwd(unsigned v, unsigned from, unsigned to)
{
  unsigned p, q, n, i;
  if ((v & 3) != 0)
    return v;
  p = v >> 2;
  if (p < from || p >= to)
    return v;
  if (a[p] == 0)
    return a[p + 1];
  n = r_size(p);
  q = a[G_HP];
  for (i = 0; i < n; i++)
    a[q + i] = a[p + i];
  a[G_HP] = q + n;
  a[p] = 0;
  a[p + 1] = q << 2;
  return q << 2;
}

unsigned r_gc()
{
  unsigned from, to, scan, h, n, i;
  from = a[G_SPACE];
  to = from + a[G_SEMI];
  a[G_HP] = a[G_OTHER];
  for (i = G_SSBASE; i < a[G_SP]; i++)
    a[i] = r_fwd(a[i], from, to);
  scan = a[G_OTHER];
  while (scan < a[G_HP]) {
    h = a[scan];
    if ((h & 1) == 0) {
      n = (h >> 1) & 2147483647;
      for (i = 1; i <= n; i++)
        a[scan + i] = r_fwd(a[scan + i], from, to);
    }
    scan = scan + r_size(scan);
  }
  a[G_SPACE] = a[G_OTHER];
  a[G_OTHER] = from;
  a[G_LIM] = a[G_SPACE] + a[G_SEMI];
  a[G_GCLIM] = a[G_LIM] - (a[G_SEMI] >> 2);
  if (a[G_HP] > a[G_GCLIM])
    halt(2);
  for (i = a[G_SP]; i < a[G_SSMAX]; i++)
    a[i] = 0;
  a[G_SSMAX] = a[G_SP];
  return 0;
}

unsigned r_nlimbs(unsigned x)
{
  if ((x & 3) != 0) {
    if (x == 1)
      return 0;
    return 1;
  }
  return a[x >> 2] >> 1;
}

unsigned r_limb(unsigned x, unsigned i)
{
  if ((x & 3) != 0) {
    if (i == 0)
      return x >> 2;
    return 0;
  }
  if (i < (a[x >> 2] >> 1))
    return a[(x >> 2) + 1 + i];
  return 0;
}

/* the number with the l limbs at a[p + 1 ..] (a[p] is free) */

unsigned r_norm(unsigned p, unsigned l)
{
  while (l > 0 && a[p + l] == 0)
    l--;
  if (l == 0)
    return 1;
  if (l == 1 && a[p + 1] < 4611686018427387904)
    return (a[p + 1] << 2) + 1;
  a[p] = l + l + 1;
  return p << 2;
}

/* 0 if x < y, 1 if x = y, 2 if x > y */

unsigned r_cmp(unsigned x, unsigned y)
{
  unsigned lx, ly, i, u, v;
  if ((x & y & 1) != 0) {
    if (x < y)
      return 0;
    if (x == y)
      return 1;
    return 2;
  }
  lx = r_nlimbs(x);
  ly = r_nlimbs(y);
  if (lx < ly)
    return 0;
  if (lx > ly)
    return 2;
  i = lx;
  while (i > 0) {
    i--;
    u = r_limb(x, i);
    v = r_limb(y, i);
    if (u < v)
      return 0;
    if (u > v)
      return 2;
  }
  return 1;
}

unsigned r_lt(unsigned x, unsigned y)
{
  if (r_cmp(x, y) == 0)
    return 5;
  return 1;
}

unsigned r_le(unsigned x, unsigned y)
{
  if (r_cmp(x, y) == 2)
    return 1;
  return 5;
}

unsigned r_min(unsigned x, unsigned y)
{
  if (r_cmp(x, y) == 2)
    return y;
  return x;
}

unsigned r_max(unsigned x, unsigned y)
{
  if (r_cmp(x, y) == 2)
    return x;
  return y;
}

unsigned r_add(unsigned x, unsigned y)
{
  unsigned s, lx, ly, l, p, i, u, v, c;
  if ((x & y & 1) != 0) {
    s = (x >> 2) + (y >> 2);
    if (s < 4611686018427387904)
      return (s << 2) + 1;
  }
  lx = r_nlimbs(x);
  ly = r_nlimbs(y);
  l = lx;
  if (ly > l)
    l = ly;
  l++;
  p = r_alloc(l + 1);
  c = 0;
  for (i = 0; i < l; i++) {
    u = r_limb(x, i);
    v = r_limb(y, i);
    s = u + v + c;
    c = carry(u, v, c);
    a[p + 1 + i] = s;
  }
  return r_norm(p, l);
}

/* x - y, 0 if y >= x */

unsigned r_sub(unsigned x, unsigned y)
{
  unsigned l, p, i, u, v, c, s;
  if ((x & y & 1) != 0) {
    if (x <= y)
      return 1;
    return x - y + 1;
  }
  if (r_cmp(x, y) != 2)
    return 1;
  l = r_nlimbs(x);
  p = r_alloc(l + 1);
  c = 1;
  for (i = 0; i < l; i++) {
    u = r_limb(x, i);
    v = ~r_limb(y, i);
    s = u + v + c;
    c = carry(u, v, c);
    a[p + 1 + i] = s;
  }
  return r_norm(p, l);
}

unsigned r_pre(unsigned x)
{
  if (x == 1)
    return 1;
  return r_sub(x, 5);
}

unsigned r_mul(unsigned x, unsigned y)
{
  unsigned u, v, lo, hi, lx, ly, p, i, j, q, c, t, s;
  if ((x & y & 1) != 0) {
    u = x >> 2;
    v = y >> 2;
    hi = mulhi(u, v);
    lo = u * v;
    if (hi == 0 && lo < 4611686018427387904)
      return (lo << 2) + 1;
  }
  lx = r_nlimbs(x);
  ly = r_nlimbs(y);
  if (lx == 0 || ly == 0)
    return 1;
  p = r_allocz(lx + ly + 1);
  for (i = 0; i < lx; i++) {
    u = r_limb(x, i);
    c = 0;
    q = p + 1 + i;
    for (j = 0; j < ly; j++) {
      v = r_limb(y, j);
      lo = u * v;
      hi = mulhi(u, v);
      t = a[q];
      s = t + lo + c;
      c = hi + carry(t, lo, c);
      a[q] = s;
      q++;
    }
    a[q] = c;
  }
  return r_norm(p, lx + ly);
}

/* whether the n limbs at a[p + 1 ..] are at least y */

unsigned r_geraw(unsigned p, unsigned n, unsigned y)
{
  unsigned i, u, v;
  i = n;
  while (i > 0) {
    i--;
    u = a[p + 1 + i];
    v = r_limb(y, i);
    if (u > v)
      return 1;
    if (u < v)
      return 0;
  }
  return 1;
}

/* x DIV y (m = 0) or x MOD y (m = 1); x DIV 0 = 0 and x MOD 0 = x */

unsigned r_divmod(unsigned x, unsigned y, unsigned m)
{
  unsigned d, lx, ly, p, i, r, u, v, cur, q1, q2, qp, rp, k, c, s;
  if (y == 1) {
    if (m == 0)
      return 1;
    return x;
  }
  if ((x & y & 1) != 0) {
    if (m == 0)
      return (((x >> 2) / (y >> 2)) << 2) + 1;
    return (((x >> 2) % (y >> 2)) << 2) + 1;
  }
  if (r_cmp(x, y) == 0) {
    if (m == 0)
      return 1;
    return x;
  }
  if ((y & 1) != 0 && y < 17179869185) {
    /* a divisor below 2^32: two steps of 32 bits per limb */
    d = y >> 2;
    lx = r_nlimbs(x);
    p = r_alloc(lx + 1);
    r = 0;
    i = lx;
    while (i > 0) {
      i--;
      u = r_limb(x, i);
      cur = (r << 32) | (u >> 32);
      q1 = cur / d;
      r = cur - q1 * d;
      cur = (r << 32) | (u & 4294967295);
      q2 = cur / d;
      r = cur - q2 * d;
      a[p + 1 + i] = (q1 << 32) | q2;
    }
    if (m == 0)
      return r_norm(p, lx);
    return (r << 2) + 1;
  }
  /* binary long division, the remainder in ly + 1 limbs at rp */
  lx = r_nlimbs(x);
  ly = r_nlimbs(y);
  qp = r_allocz(lx + 1);
  rp = r_allocz(ly + 2);
  i = 64 * lx;
  while (i > 0) {
    i--;
    c = (r_limb(x, i >> 6) >> (i & 63)) & 1;
    for (k = 0; k <= ly; k++) {
      u = a[rp + 1 + k];
      a[rp + 1 + k] = (u << 1) | c;
      c = u >> 63;
    }
    if (r_geraw(rp, ly + 1, y) != 0) {
      c = 1;
      for (k = 0; k <= ly; k++) {
        u = a[rp + 1 + k];
        v = ~r_limb(y, k);
        s = u + v + c;
        c = carry(u, v, c);
        a[rp + 1 + k] = s;
      }
      c = 1;
      a[qp + 1 + (i >> 6)] = a[qp + 1 + (i >> 6)] | (c << (i & 63));
    }
  }
  if (m == 0)
    return r_norm(qp, lx);
  return r_norm(rp, ly + 1);
}

unsigned r_exp(unsigned x, unsigned n)
{
  unsigned r;
  if ((n & 1) == 0) {
    /* an exponent >= 2^62 */
    if (x == 1 || x == 5)
      return x;
    halt(2);
  }
  r = 5;
  n = n >> 2;
  while (n != 0) {
    if ((n & 1) != 0)
      r = r_mul(r, x);
    n = n >> 1;
    if (n != 0)
      x = r_mul(x, x);
  }
  return r;
}

unsigned r_even(unsigned x)
{
  if ((r_limb(x, 0) & 1) == 0)
    return 5;
  return 1;
}

unsigned r_odd(unsigned x)
{
  if ((r_limb(x, 0) & 1) == 0)
    return 1;
  return 5;
}

unsigned r_not(unsigned x)
{
  if (x == 5)
    return 1;
  return 5;
}

/* structural equality (T = 5, F = 1) */

unsigned r_eq(unsigned x, unsigned y)
{
  unsigned px, py, h, n, i;
  while (1) {
    if (x == y)
      return 5;
    if (((x | y) & 3) != 0)
      return 1;
    px = x >> 2;
    py = y >> 2;
    h = a[px];
    if ((h & 1) == 0 && ((h >> 32) & 1) != 0)
      halt(3);
    if (h != a[py])
      return 1;
    if ((h & 1) != 0) {
      n = h >> 1;
      for (i = 1; i <= n; i++)
        if (a[px + i] != a[py + i])
          return 1;
      return 5;
    }
    n = (h >> 1) & 2147483647;
    if (n == 0)
      return 5;
    for (i = 1; i < n; i++)
      if (r_eq(a[px + i], a[py + i]) == 1)
        return 1;
    x = a[px + n];
    y = a[py + n];
  }
  return 1;
}

/* input (the serialized value at a[0]) and output (at the top of the
   heap) */

unsigned r_inlen()
{
  unsigned i, need, t;
  i = 0;
  need = 1;
  while (need != 0) {
    t = a[i];
    i++;
    need--;
    if ((t & 1) != 0)
      need = need + 2;
    else
      i = i + (t >> 1);
  }
  return i;
}

unsigned r_in()
{
  unsigned i;
  i = a[G_IP];
  a[G_IP] = i + 1;
  return a[i];
}

unsigned r_out(unsigned w)
{
  unsigned o;
  o = a[G_HP];
  if (o >= a[G_LIM])
    halt(2);
  a[o] = w;
  a[G_HP] = o + 1;
  return 0;
}

unsigned r_deser_num()
{
  unsigned t, l, p, i;
  t = r_in();
  if ((t & 1) != 0)
    halt(5);
  l = t >> 1;
  if (l == 0)
    return 1;
  p = r_alloc(l + 1);
  for (i = 0; i < l; i++)
    a[p + 1 + i] = r_in();
  return r_norm(p, l);
}

unsigned r_ser_num(unsigned x)
{
  unsigned l, i;
  l = r_nlimbs(x);
  r_out(l + l);
  for (i = 0; i < l; i++)
    r_out(r_limb(x, i));
  return 0;
}
