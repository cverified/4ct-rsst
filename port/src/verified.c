unsigned check(unsigned e)
{
  unsigned i, j, n, b, c, depth;
  b = a[e + 1];
  if (a[1048576 + b] == 0)
    return 0;
  depth = a[e] & 15;
  a[102500] = b;
  n = 1;
  for (i = 2; i <= depth; i++) {
    c = a[e + i];
    for (j = 0; j < n; j++) {
      b = a[102500 + j] - c;
      if (a[1048576 + b] == 0)
        return 0;
      a[102500 + n + j] = b;
    }
    n = 2 * n;
  }
  return 1;
}

unsigned codes(unsigned e)
{
  unsigned i, j, n, c, depth;
  depth = a[e] & 15;
  a[102500] = a[e + 1];
  n = 1;
  for (i = 2; i <= depth; i++) {
    c = a[e + i];
    for (j = 0; j < n; j++)
      a[102500 + n + j] = a[102500 + j] - c;
    n = 2 * n;
  }
  return n;
}

unsigned add(unsigned e)
{
  unsigned n, j, b, on;
  on = a[e] >> 4;
  n = codes(e);
  for (j = 0; j < n; j++) {
    b = a[102500 + j];
    if (on != 0)
      a[1048576 + b] = a[1048576 + b] + 1;
    else {
      if (b > 2147483647)
        b = 0 - b;
      a[1048576 + b] = a[1048576 + b] + 4294967296;
    }
  }
  return 0;
}

unsigned kill(unsigned e)
{
  unsigned n, j, b, w, unit, on;
  on = a[e] >> 4;
  n = codes(e);
  unit = 1;
  if (on == 0)
    unit = 4294967296;
  for (j = 0; j < n; j++) {
    b = a[102500 + j];
    if (on == 0)
      if (b > 2147483647)
        b = 0 - b;
    w = a[1048576 + b];
    if (w != 0) {
      w = w - unit;
      if ((w & (unit * 2147483647)) == 0) {
        a[1048576 - b] = 0;
        w = 0;
      }
      a[1048576 + b] = w;
    }
  }
  return 0;
}

unsigned count(unsigned cnt, unsigned ncodes)
{
  unsigned i;
  for (i = 0; i < ncodes; i++) {
    a[1048576 + i] = 9223372036854775808;
    a[1048576 - i] = 9223372036854775808;
  }
  a[1048576] = 9223372041149743104;
  for (i = 0; i < cnt; i++)
    add(a[5000000 + i]);
  for (i = 0; i < ncodes; i++)
    if ((a[1048576 + i] & 2147483647) == 0 ||
        (a[1048576 + i] & 9223372032559808512) == 0 ||
        (a[1048576 - i] & 2147483647) == 0) {
      a[1048576 + i] = 0;
      a[1048576 - i] = 0;
    }
  return 0;
}

unsigned sweep(unsigned n)
{
  unsigned i, m, e;
  m = 0;
  for (i = 0; i < n; i++) {
    e = a[5000000 + i];
    if (check(e) != 0) {
      a[5000000 + m] = e;
      m++;
    } else
      kill(e);
  }
  return m;
}

unsigned reduce(unsigned n)
{
  unsigned m;
  m = sweep(n);
  while (m < n) {
    n = m;
    m = sweep(n);
  }
  return n;
}

unsigned copy(unsigned to, unsigned from, unsigned n)
{
  unsigned i;
  for (i = 0; i < n; i++)
    a[to + i] = a[from + i];
  return 0;
}

unsigned emit(unsigned r, unsigned k, unsigned on, unsigned cnt)
{
  unsigned e, s, m, p, q, col, n;
  e = a[100600];
  n = 1 << k;
  for (s = 0; s < n; s++) {
    if (cnt > 2999998 || e > 34999900)
      return 2999999;
    col = 0;
    if (on != 0)
      col = (a[100500 + r] - 1) / 2;
    for (m = 0; m < k; m++) {
      p = a[100900 + m];
      q = a[101000 + m];
      if (((s >> m) & 1) != 0)
        q = 0 - q;
      if (on != 0) {
        a[e + 2 + m] = p + q;
        col = col - p;
        if (((s >> m) & 1) != 0)
          col = col + q + q;
        else
          col = col - q;
      } else {
        a[e + 2 + m] = 2 * (p + q);
        col = col + p + q;
      }
    }
    a[e] = k + 16 * on;
    a[e + 1] = col;
    a[2000000 + cnt] = e;
    cnt++;
    e = e + k + 2;
  }
  a[100600] = e;
  return cnt;
}

unsigned matchings(unsigned r)
{
  unsigned w, n, i, x, d, sp, k, cnt;
  a[100600] = 10000000;
  cnt = 0;
  n = a[100500 + r];
  for (w = 1; w < n; w++) {
    x = w;
    sp = 0;
    k = 0;
    for (i = 0; i < r; i++) {
      d = x % 3;
      x = x / 3;
      if (d == 1) {
        a[100800 + sp] = i;
        sp++;
      } else if (d == 2) {
        if (sp == 0)
          break;
        sp--;
        a[100900 + k] = a[100500 + i];
        a[101000 + k] = a[100500 + a[100800 + sp]];
        k++;
      }
    }
    if (i == r && sp == 0)
      cnt = emit(r, k, w >= 2 * a[100499 + r], cnt);
  }
  return cnt;
}

unsigned colourings(unsigned t, unsigned m, unsigned r, unsigned mode)
{
  unsigned j, c, i, x, top, next, s;
  a[101500 + 127] = 0;
  j = m - 1;
  a[101500 + j] = 1;
  a[101700 + j] = 6;
  while (j < m) {
    c = a[101500 + j];
    if (c > 4) {
      j++;
      a[101500 + j] = 2 * a[101500 + j];
    } else if ((c & a[101700 + j]) != 0)
      a[101500 + j] = 2 * c;
    else if (j != 0) {
      a[101564 + j] = 7 - c;
      j--;
      x = a[t + j];
      c = a[101500 + (x & 255)];
      c = c | a[101500 + ((x >> 8) & 255)];
      c = c | a[101500 + ((x >> 16) & 255)];
      c = c | a[101500 + ((x >> 24) & 255)];
      if (j + 2 == m)
        c = c | 4;
      a[101700 + j] = c;
      a[101500 + j] = 1;
    } else {
      top = a[101500 + r - 1];
      next = 2 * top;
      if (top == 4)
        next = 1;
      s = 0;
      for (i = 0; i < r; i++) {
        x = a[101500 + i];
        if (x == next)
          s = s + a[100500 + i];
        else if (x != top)
          s = s - a[100500 + i];
      }
      if (mode != 0) {
        if (a[1048576 + s] != 0)
          return 1;
      } else {
        a[1048576 + s] = 0;
        a[1048576 - s] = 0;
      }
      a[101500] = 2 * a[101500];
    }
  }
  return 0;
}

int main()
{
  unsigned i, p, ring, cnt, r, m, nlive, ncodes;
  a[100500] = 1;
  for (i = 1; i < 15; i++)
    a[100500 + i] = 3 * a[100499 + i];
  ring = 0;
  cnt = 0;
  p = 0;
  while (a[p] != 0) {
    r = a[p];
    m = a[p + 1];
    p = p + 2;
    ncodes = (a[100499 + r] + 1) / 2;
    if (r != ring) {
      ring = r;
      cnt = matchings(r);
      if (cnt == 2999999)
        return 3;
      copy(5000000, 2000000, cnt);
      count(cnt, ncodes);
      cnt = reduce(cnt);
      copy(2000000, 5000000, cnt);
      copy(8000000, 251415, 1594323);
    }
    copy(251415, 8000000, 1594323);
    copy(5000000, 2000000, cnt);
    colourings(p, m, r, 0);
    p = p + m;
    reduce(cnt);
    nlive = 0;
    for (i = 0; i < ncodes; i++)
      if (a[1048576 + i] != 0)
        nlive++;
    m = a[p];
    p = p + 1;
    if (nlive != 0) {
      if (m == 0)
        return 1;
      if (colourings(p, m, r, 1) != 0)
        return 2;
    }
    p = p + m;
  }
  return 0;
}
