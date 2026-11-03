unsigned gather(unsigned col, unsigned depth, unsigned on)
{
  unsigned i, j, mark, twopower, b, c, f, tw, un, m;
  m = a[100546];
  if (a[100545] > 27800000 - 64 || m >= 1490000)
    return 1;
  f = 8800000 + a[100545];
  tw = 1048576;
  un = 1048576;
  if (on != 0) {
    tw = 3145728;
    un = 2097152;
  }
  if (col > 2147483647) {
    if (a[200000 - col] == 0)
      return 0;
    a[f] = (0 - col) | tw;
  } else {
    if (a[200000 + col] == 0)
      return 0;
    a[f] = col | un;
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
        a[f + mark] = (0 - b) | tw;
      } else {
        if (a[200000 + b] == 0)
          return 0;
        a[f + mark] = b | un;
      }
      a[102500 + mark] = b;
      mark++;
    }
    twopower <<= 1;
  }
  a[5800000 + m] = a[100545];
  a[7300000 + m] = 0;
  a[100546] = m + 1;
  a[100545] += mark;
  for (i = 0; i < mark; i++) {
    b = a[f + i];
    c = 1000000 + 4 * (b & 1048575);
    a[c]++;
    a[c + (b >> 20)]++;
  }
  return 0;
}

unsigned collect(unsigned depth, unsigned basecol, unsigned on)
{
  unsigned i, k, nbits, col, parity, left, w;
  nbits = 1 << (depth - 1);
  for (k = 0; k < nbits; k++) {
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
    if (gather(col, depth, on) != 0)
      return 1;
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
  unsigned c;
  c = 1000000 + 4 * k;
  if (k == 0)
    return a[c + 1] != 0 || a[c + 2] != 0 || a[c + 3] != 0;
  return a[c + 1] != 0 && a[c + 2] != 0 && a[c + 3] != 0;
}

unsigned propagate(unsigned ncodes)
{
  unsigned k, m, r, e, f, g, qh, qt, nm, n;
  nm = a[100546];
  a[5800000 + nm] = a[100545];
  a[4200000] = 0;
  for (k = 0; k < ncodes; k++) {
    a[4200001 + k] = a[4200000 + k] + a[1000000 + 4 * k];
    a[1000000 + 4 * k] = a[4200000 + k];
  }
  for (m = 0; m < nm; m++)
    for (f = a[5800000 + m]; f < a[5800001 + m]; f++) {
      k = 1000000 + 4 * (a[8800000 + f] & 1048575);
      a[36600000 + a[k]] = m;
      a[k]++;
    }
  qt = 0;
  for (k = 0; k < ncodes; k++)
    if (a[200000 + k] != 0 && marked(k) == 0) {
      a[200000 + k] = 0;
      a[5000000 + qt] = k;
      qt++;
    }
  qh = 0;
  while (qh < qt) {
    k = a[5000000 + qh];
    qh++;
    for (r = a[4200000 + k]; r < a[4200001 + k]; r++) {
      m = a[36600000 + r];
      if (a[7300000 + m] != 0)
        continue;
      a[7300000 + m] = 1;
      for (f = a[5800000 + m]; f < a[5800001 + m]; f++) {
        e = a[8800000 + f];
        g = e & 1048575;
        a[1000000 + 4 * g + (e >> 20)]--;
        if (a[200000 + g] != 0 && marked(g) == 0) {
          a[200000 + g] = 0;
          a[5000000 + qt] = g;
          qt++;
        }
      }
    }
  }
  n = 0;
  for (k = 0; k < ncodes; k++)
    if (a[200000 + k] != 0)
      n++;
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
    for (i = 0; i < 4 * ncodes; i++)
      a[1000000 + i] = 0;
    a[100545] = 0;
    a[100546] = 0;
    if (enumerate() != 0)
      return 32;
    nlive = propagate(ncodes);
    e = checkcontract(nlive);
    if (e != 0)
      return e;
    count++;
  }
  if (count != 633)
    return 1;
  return 0;
}
