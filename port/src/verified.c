unsigned stillreal(unsigned col, unsigned depth, unsigned on)
{
  unsigned i, j, mark, twopower, b, c, nt, nu;
  nt = 0;
  nu = 0;
  if (col > 2147483647) {
    if (a[200000 - col] == 0)
      return 0;
    a[102600 + nt] = 0 - col;
    nt++;
  } else {
    if (a[200000 + col] == 0)
      return 0;
    a[102700 + nu] = col;
    nu++;
  }
  a[102500] = col;
  twopower = 1;
  mark = 1;
  for (i = 2; i <= depth; i++) {
    c = a[102400 + i];
    for (j = 0; j < twopower; j++) {
      b = a[102500 + j] - c;
      if (b > 2147483647) {
        if (a[200000 - b] == 0)
          return 0;
        a[102600 + nt] = 0 - b;
        nt++;
      } else {
        if (a[200000 + b] == 0)
          return 0;
        a[102700 + nu] = b;
        nu++;
      }
      a[102500 + mark] = b;
      mark++;
    }
    twopower <<= 1;
  }
  if (on != 0) {
    for (i = 0; i < nt; i++)
      a[200000 + a[102600 + i]] |= 8;
    for (i = 0; i < nu; i++)
      a[200000 + a[102700 + i]] |= 4;
  } else {
    for (i = 0; i < nt; i++)
      a[200000 + a[102600 + i]] |= 2;
    for (i = 0; i < nu; i++)
      a[200000 + a[102700 + i]] |= 2;
  }
  return 1;
}

unsigned filter(unsigned n)
{
  unsigned i, m, e, d, h, k;
  m = 0;
  for (i = 0; i < n; i++) {
    e = a[4000000 + i];
    d = a[e];
    k = d & 15;
    for (h = 2; h <= k; h++)
      a[102400 + h] = a[e + h];
    if (stillreal(a[e + 1], k, d >> 4) != 0) {
      a[4000000 + m] = e;
      m++;
    }
  }
  return m;
}

unsigned update(unsigned ncodes)
{
  unsigned i, n;
  if (a[200000] > 1)
    a[200000] = 15;
  n = 0;
  for (i = 0; i < ncodes; i++) {
    if (a[200000 + i] != 15)
      a[200000 + i] = 0;
    else {
      n++;
      a[200000 + i] = 1;
    }
  }
  return n;
}

unsigned emit(unsigned r, unsigned k, unsigned on, unsigned cnt)
{
  unsigned e, s, m, p, q, col, n;
  e = a[100600];
  n = 1 << k;
  for (s = 0; s < n; s++) {
    if (cnt > 2999998 || e > 31999900)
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
    a[1000000 + cnt] = e;
    cnt++;
    e = e + k + 2;
  }
  a[100600] = e;
  return cnt;
}

unsigned matchings(unsigned r)
{
  unsigned w, n, i, x, d, sp, k, cnt;
  a[100600] = 7000000;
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
      if (s > 2147483647)
        s = 0 - s;
      if (mode != 0) {
        if (a[200000 + s] != 0)
          return 1;
      } else
        a[200000 + s] = 0;
      a[101500] = 2 * a[101500];
    }
  }
  return 0;
}

int main()
{
  unsigned i, p, ring, cnt, r, m, n, nlive, ncodes, go;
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
    if (r != ring) {
      ring = r;
      cnt = matchings(r);
      if (cnt == 2999999)
        return 3;
    }
    ncodes = (a[100499 + r] + 1) / 2;
    for (i = 0; i < ncodes; i++)
      a[200000 + i] = 1;
    for (i = 0; i < cnt; i++)
      a[4000000 + i] = a[1000000 + i];
    colourings(p, m, r, 0);
    p = p + m;
    n = cnt;
    nlive = ncodes;
    go = 1;
    while (go != 0) {
      n = filter(n);
      i = update(ncodes);
      go = i < nlive;
      nlive = i;
    }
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
