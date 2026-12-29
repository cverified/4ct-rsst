unsigned triangle(unsigned x, unsigned y, unsigned z)
{
  a[200000 + 64 * y + x] = z + 1;
  a[200000 + 64 * z + y] = x + 1;
  a[200000 + 64 * x + z] = y + 1;
  return 0;
}

unsigned degrees(unsigned e, unsigned n, unsigned top)
{
  unsigned p, k, s;
  for (p = 0; p < 5 * n + 1; p++) {
    s = a[e + p];
    k = 8;
    while (k != 0 && (s >> (k - 1)) == 0)
      k--;
    if (top == 0 && k != 0)
      if (s != 1 << (k - 1))
        k = 0;
    a[204200 + p] = k;
  }
  return 0;
}

unsigned skeleton(unsigned n, unsigned lo, unsigned hi)
{
  unsigned i, h, k, x, y;
  for (i = 0; i < 4096; i++)
    a[200000 + i] = 0;
  for (i = lo; i < hi; i++) {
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

unsigned search(unsigned n)
{
  unsigned x, y, c, z;
  for (x = 0; x < 5 * n + 1; x++)
    if (a[204200 + x] != 0)
      for (y = 0; y < 5 * n + 1; y++) {
        z = a[200000 + 64 * x + y];
        if (z != 0 && z != 255) {
          c = a[a[1] + 16 * a[204200 + x] + a[204200 + y]];
          while (a[c] != 0) {
            if (match(c + 2, x, y, 0) != 0)
              return a[c + 1];
            if (match(c + 2, x, y, 1) != 0)
              return a[c + 1];
            c = c + a[c];
          }
        }
      }
  return 0;
}

unsigned outlets(unsigned c, unsigned e, unsigned n, unsigned x)
{
  unsigned m, i, t, p, q, s, u, split, sbit, some, all;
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

unsigned halve(unsigned e, unsigned n, unsigned p, unsigned s)
{
  unsigned i, t;
  for (i = 0; i < 5 * n + 1; i++) {
    t = a[e + i];
    a[e + 64 + i] = t;
    if (i == p) {
      a[e + i] = t & (255 - s);
      a[e + 64 + i] = t & s;
    }
  }
  return 0;
}

unsigned bound(unsigned e, unsigned n, unsigned lo, unsigned hi,
               unsigned set, unsigned v)
{
  unsigned b, f, r, i, k, t, sp, sn;
  b = e;
  e = e + 64;
  for (i = 0; i < 5 * n + 1; i++)
    a[e + i] = a[b + i];
  while (e != b) {
    if (e > 270000)
      return 0;
    f = 1000;
    r = 0;
    sp = 0;
    sn = 0;
    for (i = 0; i < n; i++)
      if (((set >> i) & 1) != 0) {
        outlets(a[2], e, n, i);
        r = r + a[204300];
        f = f + a[204301];
        if (sp == 0)
          sp = a[204302];
        outlets(a[3], e, n, i);
        f = f - a[204301];
        if (sn == 0)
          sn = a[204302];
      }
    if (f + r <= v)
      e = e - 64;
    else {
      if (f > v) {
        degrees(e, n, 0);
        skeleton(n, lo, hi);
        sp = 65536;
        if (search(n) == 0) {
          degrees(e, n, 1);
          skeleton(n, lo, hi);
          r = search(n);
          sp = 0;
          for (i = 0; i < r; i++) {
            t = a[204100 + i];
            k = a[e + t];
            if ((k & (k - 1)) != 0)
              sp = t << 8 | 1 << (a[204200 + t] - 1);
          }
          if (sp == 0)
            sp = sn;
          if (sp == 0)
            return 0;
        }
      }
      if (sp == 65536)
        e = e - 64;
      else {
        halve(e, n, sp >> 8, sp & 255);
        e = e + 64;
      }
    }
  }
  return 1;
}

int main()
{
  unsigned c, n, lo, hi, e, k, i, t, x, y, p, q, w, total;
  c = a[4];
  while (a[c] != 0) {
    n = a[c];
    lo = a[c + 1];
    hi = a[c + 2];
    c = c + 3;
    e = 210000;
    for (i = 0; i < 5 * n; i++)
      a[e + i] = 255;
    a[e + 5 * n] = a[c];
    c++;
    while (e != 209936) {
      k = a[c] >> 28;
      t = a[c] & 268435455;
      c++;
      if (k == 1) {
        halve(e, n, t >> 8, t & 255);
        e = e + 64;
      }
      if (k == 2) {
        if (bound(e, n, lo, hi, 0, 0) == 0)
          return 2;
        e = e - 64;
      }
      if (k == 3) {
        for (i = 0; i < n; i++)
          a[204400 + i] = 0;
        total = 0;
        w = 0;
        while (t != 0) {
          t--;
          x = a[c] & 65535;
          p = (a[c] >> 16) & 3;
          q = a[c] >> 18;
          c++;
          for (i = 0; i < n; i++)
            if (((x >> i) & 1) != 0)
              a[204400 + i] = a[204400 + i] + p;
          total = total + p * q;
          w = w + p;
          if (bound(e, n, lo, hi, x, q) == 0)
            return 3;
        }
        for (i = 0; i < n; i++)
          if (a[204400 + i] != 2)
            return 4;
        if (total + 120 > 20 * n + 1 + 1000 * w)
          return 5;
        e = e - 64;
      }
      if (k == 4) {
        x = t & 15;
        y = (t >> 4) & 1;
        t = t >> 5;
        for (i = 0; i < 2 * n; i++)
          a[204400 + i] = 255;
        while (t != 0) {
          t--;
          p = a[c] >> 8;
          a[204400 + p] = a[204400 + p] & a[c] & 255;
          c++;
        }
        for (i = 0; i < 2 * n; i++) {
          p = i;
          if (i >= n)
            p = i - n;
          if (y == 0)
            q = (x + p) % n;
          else {
            q = (x + n - p) % n;
            if (i >= n)
              q = (q + n - 1) % n;
          }
          if (i >= n)
            q = q + n;
          if ((a[e + q] & (255 - a[204400 + i])) != 0)
            return 6;
        }
        q = 210000;
        while (q != e + 64) {
          p = 0;
          for (i = 0; i < 2 * n; i++)
            if ((a[q + i] & a[204400 + i]) == 0)
              p = 1;
          if (p == 0)
            return 7;
          q = q + 64;
        }
        e = e - 64;
      }
      if (k == 5) {
        if (bound(e, n, lo, hi, t & 65535, t >> 16) == 0)
          return 8;
        e = e - 64;
      }
      if (k == 0 || k > 5)
        return 9;
    }
  }
  return 0;
}
