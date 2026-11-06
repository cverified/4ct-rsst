static unsigned a[300000] = {10, 100};

/*
  The first m bits of the imaginary part of the n-th zero of the Riemann
  zeta function, with n = a[0] and m = a[1].  Result: a[2] is the number
  of bits before the binary point, a[10 + i] is bit i (0 the leading
  one); a[8] = m + 1 and a[9] = a[2], so that the result is also the
  block a[9 .. 9 + m] preceded by its length; main returns 0, or 1 for
  bad input, 2 if the zero is too high for the tables, 3 if m is too
  large.

  Numbers are fixed point: L = a[2000] limbs of 64 bits, least
  significant first, two's complement, of which F = a[2001] are the
  fraction (and one the integer part).  Two builtins (compiler
  extensions) give the upper words: mulhi(x, y) of the product x y and
  carry(x, y, z) of the sum x + y + z.  A number is the index of its
  first limb in a; variables are slots of 40 words.  A complex number
  is two consecutive slots (real part first).

  Method: Z(t) = exp(i theta(t)) zeta(1/2 + i t) is real; zeta by
  Euler-Maclaurin summation, theta by the Stirling series.  The zeros
  are counted by the sign changes of Z from t = 14 (below the first
  zero) on a grid of an eighth of the average gap (64-bit precision),
  the n-th one is refined by the Illinois method at the precision m
  needs, and the bits are given only if all numbers in the remaining
  interval have the same first m bits.

  Layout: 2000 L, 2001 F, 2010 and 2011 tables valid up to; 4000 product;
  5000-11000 variables; 20000 + 40 k ln k; 61000 + 40 k k^(-1/2);
  102000 + 80 k k^(-it) (complex); 183000 + 40 k atan(k/32);
  190000 + 40 n d_n = (2 pi)^n B_n / n!; 240000 + 40 n (2 pi)^n / (n+1)!.
*/

unsigned mpzero(unsigned z)
{
  unsigned i, l;
  l = a[2000];
  for (i = 0; i < l; i++)
    a[z + i] = 0;
  return 0;
}

unsigned mpcopy(unsigned z, unsigned x)
{
  unsigned i, l;
  l = a[2000];
  for (i = 0; i < l; i++)
    a[z + i] = a[x + i];
  return 0;
}

unsigned mpint(unsigned z, unsigned k)
{
  mpzero(z);
  a[z + a[2001]] = k;
  return 0;
}

unsigned mpneg(unsigned z, unsigned x)
{
  unsigned i, l, c, u, s;
  l = a[2000];
  c = 1;
  for (i = 0; i < l; i++) {
    u = ~a[x + i];
    s = u + c;
    c = carry(u, c, 0);
    a[z + i] = s;
  }
  return 0;
}

unsigned mpadd(unsigned z, unsigned x, unsigned y)
{
  unsigned i, l, c, u, v, s;
  l = a[2000];
  c = 0;
  for (i = 0; i < l; i++) {
    u = a[x + i];
    v = a[y + i];
    s = u + v + c;
    c = carry(u, v, c);
    a[z + i] = s;
  }
  return 0;
}

/* x - y = x + ~y + 1 */

unsigned mpsub(unsigned z, unsigned x, unsigned y)
{
  unsigned i, l, c, u, v, s;
  l = a[2000];
  c = 1;
  for (i = 0; i < l; i++) {
    u = a[x + i];
    v = ~a[y + i];
    s = u + v + c;
    c = carry(u, v, c);
    a[z + i] = s;
  }
  return 0;
}

unsigned mpisneg(unsigned x)
{
  return a[x + a[2000] - 1] >> 63;
}

unsigned mpiszero(unsigned x)
{
  unsigned i, l;
  l = a[2000];
  for (i = 0; i < l; i++)
    if (a[x + i] != 0)
      return 0;
  return 1;
}

unsigned mpabs(unsigned z, unsigned x)
{
  if (mpisneg(x))
    mpneg(z, x);
  else
    mpcopy(z, x);
  return 0;
}

/* the number of bits of x >= 0 as an integer (x scaled by 2^(64 F)) */

unsigned mpbits(unsigned x)
{
  unsigned i, v, b;
  i = a[2000];
  while (i > 0) {
    i--;
    v = a[x + i];
    if (v != 0) {
      b = 64 * i;
      while (v != 0) {
        b++;
        v = v >> 1;
      }
      return b;
    }
  }
  return 0;
}

unsigned mpbit(unsigned x, unsigned b)
{
  return (a[x + (b >> 6)] >> (b & 63)) & 1;
}

/* z = x y; the products below the last fraction limbs are left out.
   The negations are inline (no calls: no frame). */

unsigned mpmul(unsigned z, unsigned x, unsigned y)
{
  unsigned l, f, i, j0, sg, xi, c, t, lo, hi, s, p, q, qe, v;
  l = a[2000];
  f = a[2001];
  sg = 0;
  if (a[x + l - 1] >> 63) {
    c = 1;
    for (i = 0; i < l; i++) {
      v = ~a[x + i];
      s = v + c;
      c = carry(v, c, 0);
      a[5000 + i] = s;
    }
    x = 5000;
    sg = 1;
  }
  if (a[y + l - 1] >> 63) {
    c = 1;
    for (i = 0; i < l; i++) {
      v = ~a[y + i];
      s = v + c;
      c = carry(v, c, 0);
      a[5040 + i] = s;
    }
    y = 5040;
    sg = sg ^ 1;
  }
  for (i = 0; i < 2 * l; i++)
    a[4000 + i] = 0;
  for (i = 0; i < l; i++) {
    xi = a[x + i];
    if (xi == 0)
      continue;
    j0 = 0;
    if (f > i + 1)
      j0 = f - 1 - i;
    c = 0;
    p = 4000 + i + j0;
    q = y + j0;
    qe = y + l;
    while (q < qe) {
      v = a[q];
      lo = xi * v;
      hi = mulhi(xi, v);
      t = a[p];
      s = t + lo + c;
      c = hi + carry(t, lo, c);
      a[p] = s;
      p++;
      q++;
    }
    a[p] = c;
  }
  if (sg) {
    c = 1;
    for (i = 0; i < l; i++) {
      v = ~a[4000 + f + i];
      s = v + c;
      c = carry(v, c, 0);
      a[z + i] = s;
    }
  } else
    for (i = 0; i < l; i++)
      a[z + i] = a[4000 + f + i];
  return 0;
}

/* z = x k and z = x / k for 0 < k < 2^32 */

unsigned mpmulu(unsigned z, unsigned x, unsigned k)
{
  unsigned i, l, c, v, lo, hi, s;
  l = a[2000];
  c = 0;
  for (i = 0; i < l; i++) {
    v = a[x + i];
    lo = v * k;
    hi = mulhi(v, k);
    s = lo + c;
    c = hi + carry(lo, c, 0);
    a[z + i] = s;
  }
  return 0;
}

unsigned mpdivu(unsigned z, unsigned x, unsigned k)
{
  unsigned i, sg, r, cur, q1, q2, v;
  sg = mpisneg(x);
  if (sg) {
    mpneg(z, x);
    x = z;
  }
  r = 0;
  i = a[2000];
  while (i > 0) {
    i--;
    v = a[x + i];
    cur = (r << 32) | (v >> 32);
    q1 = cur / k;
    r = cur - q1 * k;
    cur = (r << 32) | (v & 4294967295);
    q2 = cur / k;
    r = cur - q2 * k;
    a[z + i] = (q1 << 32) | q2;
  }
  if (sg)
    mpneg(z, z);
  return 0;
}

/* z = x 2^n, and z = x / 2^n for x >= 0 */

unsigned mpshl(unsigned z, unsigned x, unsigned n)
{
  unsigned i, q, r, v;
  q = n >> 6;
  r = n & 63;
  i = a[2000];
  while (i > 0) {
    i--;
    v = 0;
    if (i >= q) {
      v = a[x + i - q] << r;
      if (r > 0 && i >= q + 1)
        v = v | (a[x + i - q - 1] >> (64 - r));
    }
    a[z + i] = v;
  }
  return 0;
}

unsigned mpshr(unsigned z, unsigned x, unsigned n)
{
  unsigned i, l, q, r, v;
  l = a[2000];
  q = n >> 6;
  r = n & 63;
  for (i = 0; i < l; i++) {
    v = 0;
    if (i + q < l) {
      v = a[x + i + q] >> r;
      if (r > 0 && i + q + 1 < l)
        v = v | (a[x + i + q + 1] << (64 - r));
    }
    a[z + i] = v;
  }
  return 0;
}

/* z = 1 / x for x > 0 (z not x): a first approximation by integer
   division, then Newton's iteration r = r (2 - x r) */

unsigned mprecip(unsigned z, unsigned x)
{
  unsigned l, f, h, v, s, q, e, k, b, bits, all;
  l = a[2000];
  f = a[2001];
  h = l - 1;
  while (a[x + h] == 0)
    h--;
  v = a[x + h];
  s = 0;
  while ((v >> 63) == 0) {
    v = v << 1;
    s++;
  }
  if (h > 0 && s > 0)
    v = v | (a[x + h - 1] >> (64 - s));
  all = ~0;
  q = all / (v >> 32);
  mpzero(z);
  if (128 * f + s >= 64 * h + 96) {
    e = 128 * f + s - 64 * h - 96;
    k = e >> 6;
    b = e & 63;
    a[z + k] = q << b;
    if (b > 0 && k + 1 < l)
      a[z + k + 1] = q >> (64 - b);
  } else {
    e = 64 * h + 96 - 128 * f - s;
    if (e < 64)
      a[z] = q >> e;
  }
  bits = 30;
  while (bits < 64 * l + 16) {
    mpmul(5080, x, z);
    mpint(5120, 2);
    mpsub(5080, 5120, 5080);
    mpmul(z, z, 5080);
    bits = 2 * bits;
  }
  return 0;
}

/* z = x / y: both scaled so that 1 <= |y| < 2 first */

unsigned mpdiv(unsigned z, unsigned x, unsigned y)
{
  unsigned sg, by, t;
  sg = mpisneg(x) ^ mpisneg(y);
  mpabs(5200, x);
  mpabs(5240, y);
  by = mpbits(5240);
  t = 64 * a[2001] + 1;
  if (by < t) {
    mpshl(5200, 5200, t - by);
    mpshl(5240, 5240, t - by);
  }
  mprecip(5280, 5240);
  mpmul(z, 5200, 5280);
  if (sg)
    mpneg(z, z);
  return 0;
}

/* complex z = x y (z may be x or y) */

unsigned cmul(unsigned z, unsigned x, unsigned y)
{
  mpmul(6560, x, y);
  mpmul(6600, x + 40, y + 40);
  mpmul(6640, x, y + 40);
  mpmul(6680, x + 40, y);
  mpsub(z, 6560, 6600);
  mpadd(z + 40, 6640, 6680);
  return 0;
}

/* z = k^(-1/2) by Newton's iteration r = r (3 - k r^2) / 2 */

unsigned invsqrt(unsigned z, unsigned k)
{
  unsigned g, it, n, b;
  g = 1;
  while ((g + 1) * (g + 1) <= k)
    g++;
  if ((g + 1) * (g + 1) - k < k - g * g)
    g++;
  mpint(5320, g);
  mprecip(z, 5320);
  n = 6;
  b = 1;
  while (b < 64 * a[2000]) {
    b = 2 * b;
    n++;
  }
  for (it = 0; it < n; it++) {
    mpmul(5320, z, z);
    mpmulu(5320, 5320, k);
    mpint(5360, 3);
    mpsub(5360, 5360, 5320);
    mpmul(z, z, 5360);
    mpdivu(z, z, 2);
  }
  return 0;
}

/* z = atanh(1/q) = sum 1 / ((2i+1) q^(2i+1)), q < 65536 */

unsigned atanhinv(unsigned z, unsigned q)
{
  unsigned i, q2;
  mpint(5400, 1);
  mpdivu(5400, 5400, q);
  mpcopy(z, 5400);
  q2 = q * q;
  for (i = 1;; i++) {
    mpdivu(5400, 5400, q2);
    if (mpiszero(5400))
      break;
    mpdivu(5440, 5400, 2 * i + 1);
    mpadd(z, z, 5440);
  }
  return 0;
}

unsigned spf(unsigned k)
{
  unsigned d;
  if ((k & 1) == 0)
    return 2;
  for (d = 3; d * d <= k; d = d + 2)
    if (k % d == 0)
      return d;
  return k;
}

/* ln k and k^(-1/2) up to n: ln p = ln (p-1) + 2 atanh(1/(2p-1)) for a
   prime p, sums and products for the others */

unsigned tables(unsigned n)
{
  unsigned k, p, nt;
  nt = a[2010];
  if (nt == 0) {
    mpzero(20040);
    mpint(61040, 1);
    nt = 1;
  }
  for (k = nt + 1; k <= n; k++) {
    p = spf(k);
    if (p < k) {
      mpadd(20000 + 40 * k, 20000 + 40 * p, 20000 + 40 * (k / p));
      mpmul(61000 + 40 * k, 61000 + 40 * p, 61000 + 40 * (k / p));
    } else {
      atanhinv(10200, 2 * k - 1);
      mpadd(10200, 10200, 10200);
      mpadd(20000 + 40 * k, 20000 + 40 * (k - 1), 10200);
      invsqrt(61000 + 40 * k, k);
    }
  }
  if (n > nt)
    a[2010] = n;
  else
    a[2010] = nt;
  return 0;
}

/* atan(k/32) for k = 0..32 by Euler's series
   atan x = x/(1+x^2) sum_n (2n)!!/(2n+1)!! (x^2/(1+x^2))^n */

unsigned attable()
{
  unsigned k, n, d;
  for (k = 0; k <= 32; k++) {
    d = 1024 + k * k;
    mpint(10200, 32 * k);
    mpdivu(10200, 10200, d);
    mpcopy(183000 + 40 * k, 10200);
    for (n = 1;; n++) {
      mpmulu(10200, 10200, k * k);
      mpdivu(10200, 10200, d);
      mpmulu(10200, 10200, 2 * n);
      mpdivu(10200, 10200, 2 * n + 1);
      if (mpiszero(10200))
        break;
      mpadd(183000 + 40 * k, 183000 + 40 * k, 10200);
    }
  }
  return 0;
}

/* d_n = (2 pi)^n B_n / n! for n = 0, 1 and even n up to mx, from
   sum_{k=0}^{n} B_k / (k! (n-k+1)!) = 0, with e_m = (2 pi)^m / (m+1)!;
   extends the table (valid up to a[2011]) */

unsigned dtable(unsigned mx)
{
  unsigned n, k, nt;
  nt = a[2011];
  if (mx <= nt)
    return 0;
  if (nt == 0) {
    mpint(240000, 1);
    mpint(190000, 1);
    mpneg(190040, 7120);
  }
  for (k = nt + 1; k <= mx; k++) {
    mpmul(240000 + 40 * k, 240000 + 40 * (k - 1), 7160);
    mpdivu(240000 + 40 * k, 240000 + 40 * k, k + 1);
  }
  n = nt + 2 - (nt & 1);
  if (n < 2)
    n = 2;
  for (; n <= mx; n = n + 2) {
    mpcopy(10200, 240000 + 40 * n);
    mpmul(10240, 240000 + 40 * (n - 1), 190040);
    mpadd(10200, 10200, 10240);
    for (k = 2; k < n; k = k + 2) {
      mpmul(10240, 240000 + 40 * (n - k), 190000 + 40 * k);
      mpadd(10200, 10200, 10240);
    }
    mpneg(190000 + 40 * n, 10200);
  }
  a[2011] = mx;
  return 0;
}

/* z = ln x for x > 0: x = 2^e y with 1 <= y < 2, c = 1 + k/32 <= y,
   ln y = ln c + 2 atanh((y - c) / (y + c)) */

unsigned mpln(unsigned z, unsigned x)
{
  unsigned b, f, e, neg, k, i;
  f = a[2001];
  b = mpbits(x);
  if (b >= 64 * f + 1) {
    e = b - 1 - 64 * f;
    neg = 0;
    mpshr(5480, x, e);
  } else {
    e = 64 * f + 1 - b;
    neg = 1;
    mpshl(5480, x, e);
  }
  k = a[5480 + f - 1] >> 59;
  mpint(5520, 32 + k);
  mpdivu(5520, 5520, 32);
  mpsub(5560, 5480, 5520);
  mpadd(5600, 5480, 5520);
  mpdiv(5640, 5560, 5600);
  mpmul(5680, 5640, 5640);
  mpcopy(5720, 5640);
  mpcopy(5760, 5640);
  for (i = 1;; i++) {
    mpmul(5720, 5720, 5680);
    if (mpiszero(5720))
      break;
    mpdivu(5800, 5720, 2 * i + 1);
    mpadd(5760, 5760, 5800);
  }
  mpadd(z, 5760, 5760);
  mpadd(z, z, 20000 + 40 * (32 + k));
  mpmulu(5800, 7280, 5);
  mpsub(z, z, 5800);
  mpmulu(5800, 7280, e);
  if (neg)
    mpsub(z, z, 5800);
  else
    mpadd(z, z, 5800);
  return 0;
}

/* z = atan x: |x| <= 1 (else pi/2 - atan(1/|x|)), c = k/32 nearest,
   atan x = atan c + atan((x - c) / (1 + x c)) */

unsigned mpatan(unsigned z, unsigned x)
{
  unsigned sg, inv, k, i, f;
  f = a[2001];
  sg = mpisneg(x);
  mpabs(5840, x);
  inv = 0;
  mpsub(5880, 7000, 5840);
  if (mpisneg(5880)) {
    mpdiv(5840, 7000, 5840);
    inv = 1;
  }
  mpmulu(5880, 5840, 32);
  mpadd(5880, 5880, 7040);
  k = a[5880 + f];
  mpint(5880, k);
  mpdivu(5880, 5880, 32);
  mpsub(5920, 5840, 5880);
  mpmul(5960, 5840, 5880);
  mpadd(5960, 5960, 7000);
  mpdiv(6000, 5920, 5960);
  mpmul(6040, 6000, 6000);
  mpcopy(6080, 6000);
  mpcopy(6120, 6000);
  for (i = 1;; i++) {
    mpmul(6080, 6080, 6040);
    if (mpiszero(6080))
      break;
    mpdivu(6160, 6080, 2 * i + 1);
    if (i & 1)
      mpsub(6120, 6120, 6160);
    else
      mpadd(6120, 6120, 6160);
  }
  mpadd(z, 6120, 183000 + 40 * k);
  if (inv)
    mpsub(z, 7360, z);
  if (sg)
    mpneg(z, z);
  return 0;
}

/* complex z = (cos x, sin x): x - 2 pi k in [-pi, pi), divided by 2^8,
   Taylor series, then the double angle formulas 8 times */

unsigned cossin(unsigned z, unsigned x)
{
  unsigned f, k, i;
  f = a[2001];
  mpmul(6200, x, 7200);
  mpadd(6200, 6200, 7040);
  k = a[6200 + f];
  if (k >> 63) {
    k = 0 - k;
    mpmulu(6240, 7160, k);
    mpadd(6280, x, 6240);
  } else {
    mpmulu(6240, 7160, k);
    mpsub(6280, x, 6240);
  }
  mpdivu(6280, 6280, 256);
  mpmul(6320, 6280, 6280);
  mpcopy(6360, 7000);
  mpcopy(6440, 7000);
  mpcopy(6400, 6280);
  mpcopy(6480, 6280);
  for (i = 1;; i++) {
    mpmul(6360, 6360, 6320);
    mpdivu(6360, 6360, (2 * i - 1) * (2 * i));
    mpmul(6400, 6400, 6320);
    mpdivu(6400, 6400, (2 * i) * (2 * i + 1));
    if (mpiszero(6360) && mpiszero(6400))
      break;
    if (i & 1) {
      mpsub(6440, 6440, 6360);
      mpsub(6480, 6480, 6400);
    } else {
      mpadd(6440, 6440, 6360);
      mpadd(6480, 6480, 6400);
    }
  }
  for (i = 0; i < 8; i++) {
    mpmul(6520, 6440, 6480);
    mpadd(6480, 6520, 6520);
    mpmul(6520, 6440, 6440);
    mpadd(6520, 6520, 6520);
    mpsub(6440, 6520, 7000);
  }
  mpcopy(z, 6440);
  mpcopy(z + 40, 6480);
  return 0;
}

/* precision f: the constants and tables */

unsigned setprec(unsigned f)
{
  a[2001] = f;
  a[2000] = f + 1;
  a[2010] = 0;
  a[2011] = 0;
  mpint(7000, 1);
  mpdivu(7040, 7000, 2);
  mpdivu(7080, 7040, 2);
  attable();
  mpmulu(7120, 184280, 4);
  mpmulu(7160, 7120, 2);
  mprecip(7200, 7160);
  mpmul(7240, 7200, 7200);
  mpdivu(7360, 7120, 2);
  tables(64);
  mpcopy(7280, 20080);
  mpln(7320, 7120);
  return 0;
}

/* z = theta(t) = Im ln Gamma(1/4 + i t/2) - (t/2) ln pi, with
   ln Gamma(w) = ln Gamma(w + K) - sum_{j<K} ln(w + j) and Stirling's
   series sum_k B_2k / (2k (2k-1) w^(2k-1)) for |w + K| large enough */

unsigned theta(unsigned z, unsigned t)
{
  unsigned f, w0, kk, k, j;
  f = a[2001];
  w0 = (64 * f * 11) / 100 + 4;
  kk = 0;
  if (a[t + f] / 2 < w0)
    kk = w0;
  mpint(7400, kk);
  mpadd(7400, 7400, 7080);
  mpdivu(7440, t, 2);
  mpmul(7480, 7400, 7400);
  mpmul(7640, 7440, 7440);
  mpadd(7480, 7480, 7640);
  mpln(7520, 7480);
  mpdivu(7520, 7520, 2);
  mpdiv(7640, 7440, 7400);
  mpatan(7560, 7640);
  mpsub(7640, 7400, 7040);
  mpmul(7600, 7640, 7560);
  mpsub(7640, 7520, 7000);
  mpmul(7640, 7640, 7440);
  mpadd(7600, 7600, 7640);
  mprecip(7920, 7480);
  mpmul(7680, 7400, 7920);
  mpmul(7720, 7440, 7920);
  mpneg(7720, 7720);
  cmul(7760, 7680, 7680);
  mpmul(7840, 7680, 7240);
  mpmul(7880, 7720, 7240);
  for (k = 1;; k++) {
    dtable(2 * k);
    mpmul(7640, 7880, 190000 + 80 * k);
    mpadd(7600, 7600, 7640);
    if (2 * k + 2 > 64 * f + 16)
      break;
    cmul(7840, 7840, 7760);
    mpmulu(7840, 7840, (2 * k) * (2 * k - 1));
    mpmulu(7880, 7880, (2 * k) * (2 * k - 1));
    mpmul(7840, 7840, 7240);
    mpmul(7880, 7880, 7240);
    if (mpiszero(7840) && mpiszero(7880))
      break;
  }
  for (j = 0; j < kk; j++) {
    mpint(7960, j);
    mpadd(7960, 7960, 7080);
    mpdiv(7640, 7440, 7960);
    mpatan(7640, 7640);
    mpsub(7600, 7600, 7640);
  }
  mpmul(7640, 7440, 7320);
  mpsub(z, 7600, 7640);
  return 0;
}

/* zeta(1/2 + i t) in 8240 (real), 8280 (imaginary) by Euler-Maclaurin:
   sum_{k<N} k^-s + N^(1-s)/(s-1) + N^-s/2 + sum_j c_2j (s)_(2j-1)
   N^(-s-2j+1) with N >= (t + P + 18) / pi, so that the terms decrease
   by a factor 4 (P the number of fraction bits) */

unsigned zeta(unsigned t)
{
  unsigned f, nn, k, q, j;
  f = a[2001];
  nn = ((a[t + f] + 1 + 64 * f + 18) * 113) / 355 + 1;
  if (nn > 1000)
    return 1;
  tables(nn);
  mpmul(8200, t, t);
  mpint(102080, 1);
  mpzero(102120);
  mpint(8240, 1);
  mpzero(8280);
  for (k = 2; k <= nn; k++) {
    q = spf(k);
    if (q == k) {
      mpmul(8880, t, 20000 + 40 * k);
      cossin(8920, 8880);
      mpcopy(102000 + 80 * k, 8920);
      mpneg(102040 + 80 * k, 8960);
    } else
      cmul(102000 + 80 * k, 102000 + 80 * q, 102000 + 80 * (k / q));
    if (k < nn) {
      mpmul(8800, 61000 + 40 * k, 102000 + 80 * k);
      mpmul(8840, 61000 + 40 * k, 102040 + 80 * k);
      mpadd(8240, 8240, 8800);
      mpadd(8280, 8280, 8840);
    }
  }
  mpmul(8320, 61000 + 40 * nn, 102000 + 80 * nn);
  mpmul(8360, 61000 + 40 * nn, 102040 + 80 * nn);
  mpmulu(8400, 8320, nn);
  mpmulu(8440, 8360, nn);
  mpdivu(8480, 8400, 2);
  mpneg(8480, 8480);
  mpmul(8800, 8440, t);
  mpadd(8480, 8480, 8800);
  mpdivu(8520, 8440, 2);
  mpneg(8520, 8520);
  mpmul(8800, 8400, t);
  mpsub(8520, 8520, 8800);
  mpadd(8800, 8200, 7080);
  mprecip(8560, 8800);
  mpmul(8480, 8480, 8560);
  mpmul(8520, 8520, 8560);
  mpadd(8240, 8240, 8480);
  mpadd(8280, 8280, 8520);
  mpdivu(8800, 8320, 2);
  mpadd(8240, 8240, 8800);
  mpdivu(8800, 8360, 2);
  mpadd(8280, 8280, 8800);
  mpdivu(8640, 8320, 2);
  mpmul(8800, t, 8360);
  mpsub(8640, 8640, 8800);
  mpdivu(8680, 8360, 2);
  mpmul(8800, t, 8320);
  mpadd(8680, 8680, 8800);
  mpdivu(8640, 8640, nn);
  mpdivu(8680, 8680, nn);
  mpmul(8640, 8640, 7240);
  mpmul(8680, 8680, 7240);
  mpdivu(8600, 7240, nn * nn);
  for (j = 1;; j++) {
    dtable(2 * j);
    mpmul(8800, 8640, 190000 + 80 * j);
    mpmul(8840, 8680, 190000 + 80 * j);
    mpadd(8240, 8240, 8800);
    mpadd(8280, 8280, 8840);
    if (2 * j + 2 > 64 * f + 16)
      break;
    mpint(8720, 4 * j * j);
    mpsub(8720, 8720, 7080);
    mpsub(8720, 8720, 8200);
    mpmulu(8760, t, 4 * j);
    mpmul(8720, 8720, 8600);
    mpmul(8760, 8760, 8600);
    cmul(8640, 8640, 8720);
    if (mpiszero(8640) && mpiszero(8680))
      break;
  }
  return 0;
}

/* z = Z(t) = cos theta Re zeta - sin theta Im zeta */

unsigned zfun(unsigned z, unsigned t)
{
  if (zeta(t))
    return 1;
  theta(9000, t);
  cossin(9040, 9000);
  mpmul(9120, 9040, 8240);
  mpmul(9160, 9080, 8280);
  mpsub(z, 9120, 9160);
  return 0;
}

/* h = an eighth of the average gap 2 pi / ln(t / 2 pi) */

unsigned step(unsigned h, unsigned t)
{
  mpmul(10600, t, 7200);
  if (a[10600 + a[2001]] < 3)
    mpcopy(10640, 7000);
  else
    mpln(10640, 10600);
  mpdiv(h, 7160, 10640);
  mpdivu(h, h, 8);
  return 0;
}

/* x strictly between y and z */

unsigned between(unsigned x, unsigned y, unsigned z)
{
  unsigned s1, s2;
  mpsub(9640, x, y);
  mpsub(9680, x, z);
  if (mpiszero(9640) || mpiszero(9680))
    return 0;
  s1 = mpisneg(9640);
  s2 = mpisneg(9680);
  return s1 ^ s2;
}

/* the Illinois method on the bracket a = 9400, b = 9440 with
   Z(a) = 9480, Z(b) = 9520 of opposite signs, until |b - a| < 2^-bits
   or |Z(c)| < 2^-bits */

unsigned refine(unsigned bits)
{
  unsigned it, lim;
  lim = 64 * a[2001] - bits;
  for (it = 0; it < 400; it++) {
    mpsub(9640, 9440, 9400);
    mpabs(9680, 9640);
    if (mpbits(9680) <= lim)
      return 0;
    mpsub(9720, 9520, 9480);
    if (mpiszero(9720))
      mpzero(9560);
    else {
      mpdiv(9680, 9640, 9720);
      mpmul(9680, 9680, 9520);
      mpsub(9560, 9440, 9680);
    }
    if (between(9560, 9400, 9440) == 0) {
      mpadd(9560, 9400, 9440);
      mpdivu(9560, 9560, 2);
    }
    zfun(9600, 9560);
    mpabs(9680, 9600);
    if (mpbits(9680) <= lim) {
      mpcopy(9400, 9560);
      mpcopy(9440, 9560);
      return 0;
    }
    if (mpisneg(9600) != mpisneg(9520)) {
      mpcopy(9400, 9440);
      mpcopy(9480, 9520);
    } else
      mpdivu(9480, 9480, 2);
    mpcopy(9440, 9560);
    mpcopy(9520, 9600);
  }
  return 0;
}

/* change the precision of x from fo to fn > fo fraction limbs */

unsigned mpconvert(unsigned x, unsigned fo, unsigned fn)
{
  unsigned i, d;
  d = fn - fo;
  i = fn + 1;
  while (i > 0) {
    i--;
    if (i >= d)
      a[x + i] = a[x + i - d];
    else
      a[x + i] = 0;
  }
  return 0;
}

/* the number of bits of the integer part of x >= 0 */

unsigned intbits(unsigned x)
{
  unsigned v, b;
  v = a[x + a[2001]];
  b = 0;
  while (v != 0) {
    b++;
    v = v >> 1;
  }
  return b;
}

int main()
{
  unsigned n, m, cnt, f, fo, e, ok, i, b, pos, w;
  n = a[0];
  m = a[1];
  if (n == 0 || m == 0)
    return 1;
  setprec(1);
  mpint(9400, 14);
  zfun(9480, 9400);
  cnt = 0;
  for (;;) {
    step(9760, 9400);
    mpadd(9440, 9400, 9760);
    if (zfun(9520, 9440))
      return 2;
    if (mpisneg(9480) != mpisneg(9520)) {
      cnt++;
      if (cnt == n)
        break;
    }
    mpcopy(9400, 9440);
    mpcopy(9480, 9520);
  }
  refine(36);
  e = intbits(9440);
  f = 1;
  if (m + 64 > e)
    f = (m + 64 - e + 63) / 64;
  if (f < 1)
    f = 1;
  fo = 1;
  for (;;) {
    if (f > 19)
      return 3;
    mpconvert(9400, fo, f);
    mpconvert(9440, fo, f);
    setprec(f);
    for (w = 0; w < 20; w++) {
      if (zfun(9480, 9400) || zfun(9520, 9440))
        return 2;
      if (mpisneg(9480) != mpisneg(9520))
        break;
      mpsub(9640, 9440, 9400);
      mpabs(9640, 9640);
      mpint(9680, 1);
      mpshr(9680, 9680, 30);
      mpadd(9640, 9640, 9680);
      mpsub(9400, 9400, 9640);
      mpadd(9440, 9440, 9640);
    }
    refine(64 * f - 40);
    mpcopy(9800, 9400);
    mpcopy(9840, 9440);
    mpsub(9640, 9840, 9800);
    if (mpisneg(9640)) {
      mpcopy(9640, 9800);
      mpcopy(9800, 9840);
      mpcopy(9840, 9640);
    }
    mpint(9880, 1);
    mpshr(9880, 9880, 64 * f - 40);
    mpsub(9800, 9800, 9880);
    mpadd(9840, 9840, 9880);
    e = intbits(9800);
    ok = 0;
    if (intbits(9840) == e && 64 * f + e >= m) {
      pos = 64 * f + e - m;
      ok = 1;
      for (b = pos; b < 64 * f + 64; b++)
        if (mpbit(9800, b) != mpbit(9840, b))
          ok = 0;
    }
    if (ok) {
      a[2] = e;
      a[8] = m + 1;
      a[9] = e;
      for (i = 0; i < m; i++)
        a[10 + i] = mpbit(9800, pos + m - 1 - i);
      return 0;
    }
    fo = f;
    f = f + 1;
  }
  return 0;
}
