unsigned check(unsigned r)
{
  unsigned i, j, mark, twopower, b, c, depth;
  depth = a[r] & 15;
  b = a[r + 1];
  if (b > 2147483647)
    b = 0 - b;
  if (a[200000 + b] < 1073741824)
    return 0;
  a[102500] = a[r + 1];
  twopower = 1;
  mark = 1;
  for (i = 2; i <= depth; i++) {
    c = a[r + i];
    for (j = 0; j < twopower; j++) {
      b = a[102500 + j] - c;
      a[102500 + mark] = b;
      if (b > 2147483647)
        b = 0 - b;
      if (a[200000 + b] < 1073741824)
        return 0;
      mark++;
    }
    twopower <<= 1;
  }
  return 1;
}

unsigned codes(unsigned r)
{
  unsigned i, j, mark, twopower, c, depth;
  depth = a[r] & 15;
  a[102500] = a[r + 1];
  twopower = 1;
  mark = 1;
  for (i = 2; i <= depth; i++) {
    c = a[r + i];
    for (j = 0; j < twopower; j++) {
      a[102500 + mark] = a[102500 + j] - c;
      mark++;
    }
    twopower <<= 1;
  }
  return mark;
}

unsigned add(unsigned r, unsigned up)
{
  unsigned i, n, x, t, tw, un, k;
  n = codes(r);
  tw = 0;
  un = 0;
  if ((a[r] & 16) != 0) {
    tw = 20;
    un = 10;
  }
  for (i = 0; i < n; i++) {
    x = a[102500 + i];
    t = un;
    if (x > 2147483647) {
      x = 0 - x;
      t = tw;
    }
    k = 200000 + x;
    if (up != 0) {
      if (((a[k] >> t) & 1023) == 1023)
        return 1;
      a[k] += 1 << t;
    } else {
      a[k] -= 1 << t;
      if (((a[k] >> t) & 1023) == 0 && a[k] >= 1073741824)
        if (x != 0 || a[k] == 1073741824) {
          a[k] -= 1073741824;
          a[10800000 + a[100546]] = x;
          a[100546]++;
        }
    }
  }
  return 0;
}

unsigned collect(unsigned depth, unsigned basecol, unsigned on)
{
  unsigned i, k, nbits, col, parity, left, w, e;
  nbits = 1 << (depth - 1);
  for (k = 0; k < nbits; k++) {
    e = a[100545];
    if (e > 10000000 - 16)
      return 1;
    col = basecol;
    parity = a[100544] & 1;
    left = k;
    for (i = 1; i < depth; i++) {
      w = a[102100 + i];
      if ((left & 1) != 0) {
        parity ^= 1;
        a[e + i] = a[w + 1];
        col += a[w + 3];
      } else {
        a[e + i] = a[w];
        col += a[w + 2];
      }
      left >>= 1;
    }
    w = a[102100 + depth];
    if (parity != 0) {
      a[e + depth] = a[w + 1];
      col += a[w + 3];
    } else {
      a[e + depth] = a[w];
      col += a[w + 2];
    }
    a[e] = depth + 16 * on;
    a[e + 1] = col;
    if (check(e) != 0) {
      if (add(e, 1) != 0)
        return 1;
      a[100545] = e + depth + 1;
    }
  }
  return 0;
}

unsigned augment(unsigned n, unsigned depth, unsigned basecol, unsigned on)
{
  unsigned h, i, j, r, newn, lower, upper, iv, nv;
  if (collect(depth, basecol, on) != 0)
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

unsigned enumerate()
{
  unsigned p, q, n, ring, t, pp, pq;
  ring = a[100544];
  a[100545] = 1000000;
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
        return 1;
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
      return 1;
  }
  return 0;
}

unsigned marked(unsigned k)
{
  unsigned x;
  x = a[200000 + k];
  if (k == 0)
    return (x & 1073741823) != 0;
  return (x & 1023) != 0 && (x & 1047552) != 0 && (x & 1072693248) != 0;
}

unsigned revindex(unsigned ncodes)
{
  unsigned i, n, k, x, r, end;
  a[10000000] = 0;
  for (k = 0; k < ncodes; k++) {
    x = a[200000 + k];
    n = (x & 1023) + ((x >> 10) & 1023) + ((x >> 20) & 1023);
    a[10000001 + k] = a[10000000 + k] + n;
    a[10800000 + k] = a[10000000 + k];
  }
  if (a[10000000 + ncodes] > 27800000)
    return 1;
  r = 1000000;
  end = a[100545];
  while (r < end) {
    n = codes(r);
    for (i = 0; i < n; i++) {
      x = a[102500 + i];
      if (x > 2147483647)
        x = 0 - x;
      a[11600000 + a[10800000 + x]] = r;
      a[10800000 + x]++;
    }
    r += (a[r] & 15) + 1;
  }
  return 0;
}

unsigned propagate(unsigned ncodes)
{
  unsigned i, k, r, qh;
  a[100546] = 0;
  for (k = 0; k < ncodes; k++)
    if (a[200000 + k] >= 1073741824 && marked(k) == 0) {
      a[200000 + k] -= 1073741824;
      a[10800000 + a[100546]] = k;
      a[100546]++;
    }
  qh = 0;
  while (qh < a[100546]) {
    k = a[10800000 + qh];
    qh++;
    for (i = a[10000000 + k]; i < a[10000001 + k]; i++) {
      r = a[11600000 + i];
      if ((a[r] & 32) == 0) {
        a[r] |= 32;
        add(r, 0);
      }
    }
  }
  return 0;
}

unsigned countlive(unsigned ncodes)
{
  unsigned k, n;
  n = 0;
  for (k = 0; k < ncodes; k++) {
    a[200000 + k] >>= 30;
    n += a[200000 + k];
  }
  return n;
}

int main()
{
  unsigned i, e, count, ring, ncodes, nlive;
  a[100501] = 1;
  for (i = 2; i < 17; i++)
    a[100500 + i] = 3 * a[100499 + i];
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
    for (i = 0; i < ncodes; i++)
      a[200000 + i] <<= 30;
    if (enumerate() != 0)
      return 32;
    if (revindex(ncodes) != 0)
      return 32;
    propagate(ncodes);
    nlive = countlive(ncodes);
    e = checkcontract(nlive);
    if (e != 0)
      return e;
    count++;
  }
  if (count != 633)
    return 1;
  return 0;
}
