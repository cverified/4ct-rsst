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

unsigned checkreality(unsigned depth, unsigned basecol, unsigned on)
{
  unsigned i, k, nbits, col, parity, left, bit, rt, w;
  bit = a[100541];
  rt = a[100542];
  nbits = 1 << (depth - 1);
  k = 0;
  while (k < nbits) {
    if (bit == 0) {
      bit = 1;
      rt++;
      if (rt > a[100543])
        return 1;
    }
    if ((bit & a[110000 + rt]) != 0) {
      col = basecol;
      parity = a[100544] & 1;
      left = k;
      for (i = 1; i < depth; i++) {
        w = a[102100 + i];
        if ((left & 1) != 0) {
          parity ^= 1;
          a[102400 + i] = a[w + 1];
          col += a[w + 3];
        } else {
          a[102400 + i] = a[w];
          col += a[w + 2];
        }
        left >>= 1;
      }
      w = a[102100 + depth];
      if (parity != 0) {
        a[102400 + depth] = a[w + 1];
        col += a[w + 3];
      } else {
        a[102400 + depth] = a[w];
        col += a[w + 2];
      }
      if (stillreal(col, depth, on) == 0)
        a[110000 + rt] ^= bit;
    }
    k++;
    bit <<= 1;
  }
  a[100541] = bit;
  a[100542] = rt;
  return 0;
}

unsigned augment(unsigned n, unsigned depth, unsigned basecol, unsigned on)
{
  unsigned h, i, j, r, newn, lower, upper, iv, nv;
  if (checkreality(depth, basecol, on) != 0)
    return 1;
  iv = 102200 + 16 * depth;
  depth++;
  nv = 102200 + 16 * depth;
  for (r = 1; r <= n; r++) {
    lower = a[iv + 2 * r - 1];
    upper = a[iv + 2 * r];
    for (i = lower + 1; i <= upper; i++)
      for (j = lower; j < i; j++) {
        a[102100 + depth] = 101000 + 64 * i + 4 * j;
        for (h = 1; h < 2 * r - 1; h++)
          a[nv + h] = a[iv + h];
        newn = r - 1;
        if (j > lower + 1) {
          newn++;
          a[nv + h] = lower;
          a[nv + h + 1] = j - 1;
          h += 2;
        }
        if (i > j + 1) {
          newn++;
          a[nv + h] = j + 1;
          a[nv + h + 1] = i - 1;
          h += 2;
        }
        if (augment(newn, depth, basecol, on) != 0)
          return 1;
      }
  }
  return 0;
}

unsigned testmatch()
{
  unsigned p, q, n, ring, t, pp, pq;
  ring = a[100544];
  a[100541] = 1;
  a[100542] = 0;
  for (p = 2; p <= ring; p++)
    for (q = 1; q < p; q++) {
      t = 101000 + 64 * p + 4 * q;
      pp = a[100500 + p];
      pq = a[100500 + q];
      a[t] = 2 * (pp + pq);
      a[t + 1] = 2 * (pp - pq);
      a[t + 2] = pp + pq;
      a[t + 3] = pp - pq;
    }
  for (p = 2; p < ring; p++)
    for (q = 1; q < p; q++) {
      n = 0;
      a[102101] = 101000 + 64 * p + 4 * q;
      if (q >= 3) {
        n = 1;
        a[102217] = 1;
        a[102218] = q - 1;
      }
      if (p >= q + 3) {
        n++;
        a[102216 + 2 * n - 1] = q + 1;
        a[102216 + 2 * n] = p - 1;
      }
      if (augment(n, 1, 0, 0) != 0)
        return 32;
    }
  for (p = 2; p <= ring; p++)
    for (q = 1; q < p; q++) {
      t = 101000 + 64 * p + 4 * q;
      pp = a[100500 + p];
      pq = a[100500 + q];
      a[t] = pp + pq;
      a[t + 1] = pp - pq;
      a[t + 2] = 0 - pp - pq;
      a[t + 3] = 0 - pp - 2 * pq;
    }
  for (q = 1; q < ring; q++) {
    n = 0;
    a[102101] = 101000 + 64 * ring + 4 * q;
    if (q >= 3) {
      n = 1;
      a[102217] = 1;
      a[102218] = q - 1;
    }
    if (ring >= q + 3) {
      n++;
      a[102216 + 2 * n - 1] = q + 1;
      a[102216 + 2 * n] = ring - 1;
    }
    if (augment(n, 1, (a[100500 + ring + 1] - 1) / 2, 1) != 0)
      return 32;
  }
  return 0;
}

unsigned updatelive(unsigned ncodes)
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

int main()
{
  unsigned i, e, count, ring, ncodes, nlive, n, nchar, go, ones;
  a[100501] = 1;
  for (i = 2; i < 17; i++)
    a[100500 + i] = 3 * a[100499 + i];
  a[100520] = 0;
  a[100521] = 0;
  a[100522] = 1;
  a[100523] = 3;
  a[100524] = 10;
  a[100525] = 30;
  a[100526] = 95;
  a[100527] = 301;
  a[100528] = 980;
  a[100529] = 3228;
  a[100530] = 10797;
  a[100531] = 36487;
  a[100532] = 124542;
  a[100533] = 428506;
  a[100534] = 1485003;
  ones = 0;
  ones = ~ones;
  a[100540] = 0;
  count = 0;
  while (a[a[100540]] != 0) {
    e = readconf();
    if (e != 0)
      return e;
    e = findangles();
    if (e != 0)
      return e;
    ring = a[100001];
    if (ring > 14)
      return 43;
    a[100544] = ring;
    ncodes = (a[100500 + ring] + 1) / 2;
    for (i = 0; i < ncodes; i++)
      a[200000 + i] = 1;
    nlive = findlive(ncodes);
    if (ncodes - nlive != a[100002])
      return 31;
    nchar = a[100520 + ring] / 32 + 1;
    a[100543] = nchar;
    for (i = 0; i <= nchar; i++)
      a[110000 + i] = ones;
    go = 1;
    while (go != 0) {
      if (testmatch() != 0)
        return 32;
      n = updatelive(ncodes);
      go = n < nlive && n > 0;
      nlive = n;
    }
    e = checkcontract(nlive);
    if (e != 0)
      return e;
    count++;
  }
  if (count != 633)
    return 1;
  return 0;
}
