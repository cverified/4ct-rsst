unsigned triangle(unsigned x, unsigned y, unsigned z)
{
  a[200000 + 64 * y + x] = z + 1;
  a[200000 + 64 * z + y] = x + 1;
  a[200000 + 64 * x + z] = y + 1;
  return 0;
}

unsigned degrees(unsigned e, unsigned top)
{
  unsigned n, p, k, s;
  n = a[204500];
  for (p = 0; p < 5 * n + 1; p++) {
    s = a[e + p];
    k = 8;
    while (k != 0 && (s >> (k - 1)) == 0)
      k--;
    if (top == 0 && k != 0)
      if ((s & (s - 1)) != 0)
        k = 0;
    a[204200 + p] = k;
  }
  return 0;
}

unsigned skeleton()
{
  unsigned n, i, h, k, x, y;
  n = a[204500];
  for (i = 0; i < 4096; i++)
    a[200000 + i] = 0;
  for (i = a[204501]; i < a[204502]; i++) {
    h = i - 1;
    if (i == 0)
      h = n - 1;
    triangle(5 * n, i, h);
    triangle(h, i, n + h);
    k = a[204200 + i];
    if (k == 0) {
      a[200000 + 64 * (n + h) + n + i] = 255;
      a[200000 + 64 * (n + i) + n + h] = 255;
    }
    if (k != 0 && k < 5) {
      x = n + h;
      y = 2 * n + i;
      while (k != 1) {
        triangle(x, i, y);
        x = y;
        y = y + n;
        k--;
      }
      triangle(x, i, n + i);
    }
  }
  return 0;
}

unsigned match(unsigned c, unsigned x, unsigned y, unsigned o)
{
  unsigned m, t, p, q, z;
  a[204100] = x;
  a[204101] = y;
  m = a[c];
  while (m != 0) {
    c++;
    t = a[c];
    p = a[204100 + (t & 31)];
    q = a[204100 + ((t >> 5) & 31)];
    if (o != 0)
      z = a[200000 + 64 * p + q];
    else
      z = a[200000 + 64 * q + p];
    if (z == 0 || z == 255)
      return 0;
    z--;
    p = 204100 + ((t >> 10) & 31);
    t = t >> 15;
    if (t != 0) {
      if (t != 15 && a[204200 + z] != t)
        return 0;
      a[p] = z;
    } else if (a[p] != z)
      return 0;
    m--;
  }
  c++;
  m = a[c];
  while (m != 0) {
    c++;
    t = a[c];
    p = a[204100 + (t & 31)];
    q = a[204100 + (t >> 5)];
    if (p == q || a[200000 + 64 * p + q] != 0 || a[200000 + 64 * q + p] != 0)
      return 0;
    m--;
  }
  return 1;
}

unsigned entries(unsigned c, unsigned x, unsigned y)
{
  while (a[c] != 0) {
    if (match(c + 2, x, y, 0) != 0)
      return a[c + 1];
    if (match(c + 2, x, y, 1) != 0)
      return a[c + 1];
    c = c + a[c];
  }
  return 0;
}

unsigned search()
{
  unsigned n, x, y, z;
  n = a[204500];
  for (x = 0; x < 5 * n + 1; x++)
    if (a[204200 + x] != 0)
      for (y = 0; y < 5 * n + 1; y++) {
        z = a[200000 + 64 * x + y];
        if (z != 0 && z != 255) {
          z = entries(a[16 * a[204200 + x] + a[204200 + y]], x, y);
          if (z != 0)
            return z;
        }
      }
  return 0;
}

unsigned outlets(unsigned c, unsigned e, unsigned x)
{
  unsigned n, m, i, t, p, q, s, u, split, sbit, some, all;
  n = a[204500];
  some = 0;
  all = 0;
  split = 0;
  sbit = 0;
  while (a[c] != 0) {
    m = a[c];
    u = 0;
    for (i = 0; i < m; i++) {
      c++;
      t = a[c];
      s = t & 255;
      p = 5 * n;
      if (t < 65536)
        p = ((t >> 8) & 15) * n + (x + n + (t >> 12) - 4) % n;
      q = a[e + p];
      if ((q & s) == 0)
        u = 2;
      else if (u == 0 && (q & s) != q) {
        u = 1;
        if (split == 0)
          sbit = p << 8 | s;
      }
    }
    c++;
    if (u == 0)
      all++;
    if (u == 1) {
      some++;
      if (split == 0)
        split = sbit;
    }
  }
  a[204300] = some;
  a[204301] = all;
  a[204302] = split;
  return 0;
}

unsigned halve(unsigned e, unsigned p, unsigned s)
{
  unsigned i, t;
  for (i = 0; i < 61; i++) {
    t = a[e + i];
    a[e + 64 + i] = t;
    if (i == p) {
      a[e + i] = t & (255 - s);
      a[e + 64 + i] = t & s;
    }
  }
  return 0;
}

unsigned flows(unsigned e, unsigned set)
{
  unsigned n, i, f, r, sp, sn;
  n = a[204500];
  f = 1000;
  r = 0;
  sp = 0;
  sn = 0;
  for (i = 0; i < n; i++)
    if (((set >> i) & 1) != 0) {
      outlets(a[160], e, i);
      r = r + a[204300];
      f = f + a[204301];
      if (sp == 0)
        sp = a[204302];
      outlets(a[161], e, i);
      f = f - a[204301];
      if (sn == 0)
        sn = a[204302];
    }
  a[204310] = sp;
  a[204311] = sn;
  a[204312] = f;
  return f + r;
}

unsigned leaf(unsigned e)
{
  unsigned i, r, t, k, sp;
  degrees(e, 0);
  skeleton();
  if (search() != 0)
    return 65536;
  degrees(e, 1);
  skeleton();
  r = search();
  sp = a[204311];
  for (i = 0; i < r; i++) {
    t = a[204100 + i];
    k = a[e + t];
    if ((k & (k - 1)) != 0)
      sp = t << 8 | 1 << (a[204200 + t] - 1);
  }
  return sp;
}

unsigned bound(unsigned e, unsigned set, unsigned v)
{
  unsigned b, i, sp, fuel;
  b = e;
  e = e + 64;
  for (i = 0; i < 61; i++)
    a[e + i] = a[b + i];
  fuel = 1000000000;
  while (e != b) {
    if (fuel == 0 || e > 270000)
      return 0;
    fuel--;
    sp = 65536;
    if (flows(e, set) > v) {
      sp = a[204310];
      if (a[204312] > v)
        sp = leaf(e);
    }
    if (sp == 0)
      return 0;
    if (sp == 65536)
      e = e - 64;
    else {
      halve(e, sp >> 8, sp & 255);
      e = e + 64;
    }
  }
  return 1;
}

unsigned charges(unsigned c, unsigned e, unsigned t)
{
  unsigned n, i, x, p, q, total, w;
  n = a[204500];
  if (n == 12)
    return bound(e, 32, 1005);
  if (t == 0)
    return bound(e, 0, 0);
  for (i = 0; i < n; i++)
    a[204400 + i] = 0;
  total = 0;
  w = 0;
  while (t != 0) {
    t--;
    x = a[c] & 65535;
    p = (a[c] >> 16) & 3;
    q = (a[c] >> 18) & 65535;
    c++;
    for (i = 0; i < n; i++)
      if (((x >> i) & 1) != 0)
        a[204400 + i] = a[204400 + i] + p;
    total = total + p * q;
    w = w + p;
    if (bound(e, x, q) == 0)
      return 0;
  }
  for (i = 0; i < n; i++)
    if (a[204400 + i] != 2)
      return 0;
  return total + 120 <= 20 * n + 1 + 1000 * w;
}

unsigned symmetry(unsigned c, unsigned e, unsigned t)
{
  unsigned n, i, x, y, p, q;
  n = a[204500];
  x = t & 15;
  y = (t >> 4) & 1;
  t = t >> 5;
  for (i = 0; i < 2 * n; i++)
    a[204400 + i] = 255;
  while (t != 0) {
    t--;
    p = (a[c] >> 8) & 31;
    a[204400 + p] = a[204400 + p] & a[c] & 255;
    c++;
  }
  for (i = 0; i < 2 * n; i++) {
    p = i % n;
    if (y == 0)
      q = (x + p) % n;
    else
      q = (x + 2 * n - p - i / n) % n;
    if ((a[e + i / n * n + q] & (255 - a[204400 + i])) != 0)
      return 0;
  }
  q = 210000;
  while (q != e + 64) {
    p = 0;
    for (i = 0; i < 2 * n; i++)
      if ((a[q + i] & a[204400 + i]) == 0)
        p = 1;
    if (p == 0)
      return 0;
    q = q + 64;
  }
  return 1;
}

unsigned cases(unsigned c)
{
  unsigned n, i, k, t, e, ok;
  n = a[204500];
  e = 210000;
  for (i = 0; i < 5 * n; i++)
    a[e + i] = 255;
  a[e + 5 * n] = 1 << (n - 5);
  while (e != 209936) {
    if (c > 150000 || e > 240000)
      return 0;
    k = (a[c] >> 28) & 7;
    t = a[c] & 268435455;
    c++;
    ok = 0;
    if (k == 1) {
      halve(e, t >> 8, t & 255);
      e = e + 128;
      ok = 1;
    }
    if (k == 2 && t < 32) {
      ok = charges(c, e, t);
      c = c + t;
    }
    if (k == 3 && t < 4096 && n < 12) {
      ok = symmetry(c, e, t);
      c = c + (t >> 5);
    }
    if (ok == 0)
      return 0;
    e = e - 64;
  }
  return c;
}

int main()
{
  unsigned n, c;
  c = a[162];
  for (n = 5; n < 13; n++) {
    a[204500] = n;
    a[204501] = 0;
    a[204502] = n;
    if (n == 12) {
      a[204501] = 2;
      a[204502] = 11;
    }
    c = cases(c);
    if (c == 0)
      return n;
  }
  return 0;
}
