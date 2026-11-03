unsigned readconf()
{
  unsigned p, n, r, i, j, k, d, q, s, t;
  p = a[100540];
  for (i = 0; i < 4; i++)
    a[100000 + i] = a[p + i];
  n = a[100000];
  r = a[100001];
  p += 4;
  if (n >= 27)
    return 17;
  k = a[p];
  if (k > 4)
    return 13;
  for (i = 0; i <= 2 * k; i++)
    a[100004 + i] = a[p + i];
  p += 2 * k + 1;
  for (i = 1; i <= n; i++) {
    d = a[p + 1];
    if (a[p] != i)
      return 14;
    if (d >= 13)
      return 14;
    for (j = 0; j <= d; j++)
      a[100000 + 16 * i + j] = a[p + 1 + j];
    p += d + 2;
  }
  a[100540] = p;
  if (r < 2 || n <= r)
    return 57;
  for (i = 1; i <= n; i++) {
    d = a[100000 + 16 * i];
    if (i <= r && d < 3)
      return 57;
    if (i > r && d < 5)
      return 57;
    if (d >= n)
      return 57;
  }
  for (i = 1; i <= n; i++) {
    t = 100000 + 16 * i;
    for (j = 1; j <= a[t]; j++)
      if (a[t + j] < 1 || a[t + j] > n)
        return 57;
  }
  for (i = 1; i <= r; i++) {
    t = 100000 + 16 * i;
    d = a[t];
    if (i == r)
      q = 1;
    else
      q = i + 1;
    if (a[t + 1] != q)
      return 57;
    if (i == 1)
      q = r;
    else
      q = i - 1;
    if (a[t + d] != q)
      return 57;
    for (j = 2; j < d; j++)
      if (a[t + j] <= r || a[t + j] > n)
        return 57;
  }
  s = 0;
  for (i = 1; i <= n; i++)
    s += a[100000 + 16 * i];
  if (s != 6 * (n - 1) - 2 * r)
    return 57;
  for (i = r + 1; i <= n; i++) {
    t = 100000 + 16 * i;
    d = a[t];
    k = 0;
    for (j = 1; j <= d; j++) {
      if (j < d)
        q = j + 1;
      else
        q = 1;
      if (a[t + j] > r && a[t + q] <= r) {
        k++;
        if (j < d - 1)
          q = j + 2;
        else
          q = j + 2 - d;
        if (a[t + q] <= r)
          k++;
      }
    }
    if (k > 2)
      return 57;
  }
  for (i = 1; i <= n; i++) {
    t = 100000 + 16 * i;
    d = a[t];
    for (j = 1; j <= d; j++) {
      if (j == d) {
        if (i <= r)
          continue;
        q = a[t + 1];
      } else
        q = a[t + j + 1];
      k = a[t + j];
      s = 100000 + 16 * k;
      for (p = 1; p < a[s]; p++)
        if (q == a[s + p] && i == a[s + p + 1])
          break;
      if (p == a[s] && (q != a[s + p] || i != a[s + 1]))
        return 57;
    }
  }
  return 0;
}

unsigned ininterval(unsigned g)
{
  unsigned d, j, first, last, worried, length;
  d = a[g];
  first = 1;
  while (first < d && a[106000 + a[g + first]] == 0)
    first++;
  if (first == d)
    return a[106000 + a[g + d]];
  last = first;
  while (last < d && a[106000 + a[g + last + 1]] != 0)
    last++;
  length = last - first + 1;
  if (last == d)
    return length;
  if (first > 1) {
    for (j = last + 2; j <= d; j++)
      if (a[106000 + a[g + j]] != 0)
        return 0;
    return length;
  }
  worried = 0;
  for (j = last + 2; j <= d; j++) {
    if (a[106000 + a[g + j]] != 0) {
      length++;
      worried = 1;
    } else if (worried != 0)
      return 0;
  }
  return length;
}

unsigned strip()
{
  unsigned d, h, u, v, w, x, verts, ring, term, maxint, maxes, inter;
  unsigned maxdeg, best, first, previous, g;
  best = 0;
  for (u = 1; u < 27; u++)
    for (v = 1; v < 27; v++)
      a[104800 + 32 * u + v] = 0;
  verts = a[100000];
  ring = a[100001];
  for (v = 1; v <= ring; v++) {
    if (v > 1)
      u = v - 1;
    else
      u = ring;
    a[104800 + 32 * u + v] = v;
    a[104800 + 32 * v + u] = v;
  }
  for (v = 1; v <= verts; v++)
    a[106000 + v] = 0;
  term = 3 * (verts - 1) - ring;
  for (x = ring + 1; x <= verts; x++) {
    maxint = 0;
    maxes = 0;
    for (v = ring + 1; v <= verts; v++) {
      if (a[106000 + v] != 0)
        continue;
      inter = ininterval(100000 + 16 * v);
      if (inter > maxint) {
        maxint = inter;
        maxes = 1;
        a[106051] = v;
      } else if (inter == maxint) {
        maxes++;
        a[106050 + maxes] = v;
      }
    }
    maxdeg = 0;
    for (h = 1; h <= maxes; h++) {
      d = a[100000 + 16 * a[106050 + h]];
      if (d > maxdeg) {
        maxdeg = d;
        best = a[106050 + h];
      }
    }
    g = 100000 + 16 * best;
    d = a[g];
    first = 1;
    previous = a[106000 + a[g + d]];
    while (previous != 0 || a[106000 + a[g + first]] == 0) {
      previous = a[106000 + a[g + first]];
      first++;
      if (first > d) {
        first = 1;
        break;
      }
    }
    h = first;
    while (a[106000 + a[g + h]] != 0) {
      a[104800 + 32 * best + a[g + h]] = term;
      a[104800 + 32 * a[g + h] + best] = term;
      term--;
      if (h == d) {
        if (first == 1)
          break;
        h = 0;
      }
      h++;
    }
    a[106000 + best] = 1;
  }
  for (x = 1; x <= ring; x++) {
    maxint = 0;
    for (v = 1; v <= ring; v++) {
      if (a[106000 + v] != 0)
        continue;
      if (v > 1)
        u = v - 1;
      else
        u = ring;
      if (v < ring)
        w = v + 1;
      else
        w = 1;
      inter = 3 * a[100000 + 16 * v] + 4 * (a[106000 + u] + a[106000 + w]);
      if (inter > maxint) {
        maxint = inter;
        best = v;
      }
    }
    g = 100000 + 16 * best;
    if (best > 1)
      u = best - 1;
    else
      u = ring;
    if (a[106000 + u] != 0) {
      for (h = a[g] - 1; h >= 2; h--) {
        a[104800 + 32 * best + a[g + h]] = term;
        a[104800 + 32 * a[g + h] + best] = term;
        term--;
      }
    } else {
      for (h = 2; h < a[g]; h++) {
        a[104800 + 32 * best + a[g + h]] = term;
        a[104800 + 32 * a[g + h] + best] = term;
        term--;
      }
    }
    a[106000 + best] = 1;
  }
  return 0;
}

unsigned findangles()
{
  unsigned p, q, s, h, i, j, u, v, w, n, ring, edges, cnt, d, t;
  n = a[100000];
  ring = a[100001];
  edges = 3 * n - 3 - ring;
  if (edges >= 62)
    return 20;
  strip();
  for (i = 0; i < 63; i++)
    a[105700 + i] = 0;
  a[105700] = a[100004];
  if (a[105700] > 4)
    return 27;
  for (i = 5; i <= 2 * a[105700] + 4; i++)
    if (a[100000 + i] < 1 || a[100000 + i] > n)
      return 29;
  a[105762] = a[100003];
  for (i = 1; i <= a[105700]; i++) {
    u = a[100000 + 2 * i + 3];
    v = a[100000 + 2 * i + 4];
    if (a[104800 + 32 * u + v] < 1)
      return 29;
    a[105700 + a[104800 + 32 * u + v]] = 1;
  }
  for (i = 1; i <= ring; i++)
    if (a[105700 + i] != 0)
      return 21;
  for (i = 1; i <= edges; i++) {
    a[103000 + 8 * i] = 0;
    a[103600 + 8 * i] = 0;
    a[104200 + 8 * i] = 0;
  }
  a[103000] = n;
  a[103001] = ring;
  a[103002] = edges;
  a[103600] = n;
  a[103601] = ring;
  a[103602] = edges;
  for (v = 1; v <= n; v++) {
    d = a[100000 + 16 * v];
    for (h = 1; h <= d; h++) {
      if (v <= ring && h == d)
        continue;
      if (h < d)
        i = h + 1;
      else
        i = 1;
      u = a[100000 + 16 * v + h];
      w = a[100000 + 16 * v + i];
      p = a[104800 + 32 * v + w];
      q = a[104800 + 32 * u + w];
      s = a[104800 + 32 * u + v];
      if (a[105700 + p] != 0 && a[105700 + q] != 0)
        return 22;
      if (p > s) {
        t = 103000 + 8 * s;
        a[t]++;
        a[t + a[t]] = p;
        if (a[105700 + p] == 0 && a[105700 + q] == 0 && a[105700 + s] == 0) {
          t = 103600 + 8 * s;
          a[t]++;
          a[t + a[t]] = p;
        }
        if (a[105700 + q] != 0) {
          t = 104200 + 8 * s;
          a[t]++;
          a[t + a[t]] = p;
        }
      }
      if (q > s) {
        t = 103000 + 8 * s;
        a[t]++;
        a[t + a[t]] = q;
        if (a[105700 + p] == 0 && a[105700 + q] == 0 && a[105700 + s] == 0) {
          t = 103600 + 8 * s;
          a[t]++;
          a[t + a[t]] = q;
        }
        if (a[105700 + p] != 0) {
          t = 104200 + 8 * s;
          a[t]++;
          a[t + a[t]] = q;
        }
      }
    }
  }
  if (a[105700] < 4)
    return 0;
  for (v = ring + 1; v <= n; v++) {
    d = a[100000 + 16 * v];
    cnt = 0;
    for (i = 1; i <= d; i++) {
      u = a[100000 + 16 * v + i];
      for (j = 5; j <= 12; j++)
        if (u == a[100000 + j]) {
          cnt++;
          break;
        }
    }
    if (cnt < 3)
      continue;
    if (d >= 6)
      return 0;
    for (u = 1; u <= n; u++)
      a[106100 + u] = 0;
    for (i = 1; i <= d; i++)
      a[106100 + a[100000 + 16 * v + i]] = 1;
    for (j = 5; j <= 12; j++)
      if (a[106100 + a[100000 + j]] == 0)
        return 0;
  }
  return 28;
}

unsigned record(unsigned bigno)
{
  unsigned i, s, mn, mx, w, colno, ring;
  ring = a[103001];
  for (i = 1; i < 5; i++)
    a[106150 + i] = 0;
  for (i = 1; i <= ring; i++) {
    s = 7 - a[105800 + a[103000 + 8 * i + 1]];
    s -= a[105800 + a[103000 + 8 * i + 2]];
    a[106150 + s] += a[100500 + i];
  }
  mn = a[106154];
  mx = mn;
  for (i = 1; i <= 2; i++) {
    w = a[106150 + i];
    if (w < mn)
      mn = w;
    else if (w > mx)
      mx = w;
  }
  colno = bigno - 2 * mn - mx;
  if (a[200000 + colno] != 0) {
    a[200000 + colno] = 0;
    return 1;
  }
  return 0;
}

unsigned findlive(unsigned ncodes)
{
  unsigned i, j, u, ring, edges, extent, bigno, t;
  ring = a[103001];
  edges = a[103002];
  bigno = (a[100500 + ring + 1] - 1) / 2;
  a[105800 + edges] = 1;
  j = edges - 1;
  a[105800 + j] = 2;
  a[105900 + j] = 5;
  extent = 0;
  while (1) {
    while ((a[105900 + j] & a[105800 + j]) != 0) {
      a[105800 + j] <<= 1;
      while ((a[105800 + j] & 8) != 0) {
        if (j >= edges - 1)
          return ncodes - extent;
        j++;
        a[105800 + j] <<= 1;
      }
    }
    if (j == ring + 1) {
      extent += record(bigno);
      a[105800 + j] <<= 1;
      while ((a[105800 + j] & 8) != 0) {
        if (j >= edges - 1)
          return ncodes - extent;
        j++;
        a[105800 + j] <<= 1;
      }
    } else {
      j--;
      t = 103000 + 8 * j;
      a[105800 + j] = 1;
      u = 0;
      for (i = 1; i <= a[t]; i++)
        u |= a[105800 + a[t + i]];
      a[105900 + j] = u;
    }
  }
}

unsigned inlive(unsigned bigno)
{
  unsigned i, mn, mx, w, colno, ring;
  ring = a[103601];
  for (i = 1; i < 5; i++)
    a[106150 + i] = 0;
  for (i = 1; i <= ring; i++)
    a[106150 + a[105800 + i]] += a[100500 + i];
  mn = a[106154];
  mx = mn;
  for (i = 1; i <= 2; i++) {
    w = a[106150 + i];
    if (w < mn)
      mn = w;
    else if (w > mx)
      mx = w;
  }
  colno = bigno - 2 * mn - mx;
  return a[200000 + colno];
}

unsigned checkcontract(unsigned nlive)
{
  unsigned i, j, u, ring, bigno, start, s, t;
  if (nlive == 0) {
    if (a[105700] == 0)
      return 0;
    return 23;
  }
  if (a[105700] == 0)
    return 24;
  if (nlive != a[105762])
    return 25;
  ring = a[103601];
  bigno = (a[100500 + ring + 1] - 1) / 2;
  start = a[103602];
  while (a[105700 + start] != 0)
    start--;
  a[105800 + start] = 1;
  j = start - 1;
  while (a[105700 + j] != 0)
    j--;
  t = 103600 + 8 * j;
  s = 104200 + 8 * j;
  a[105800 + j] = 1;
  u = 4;
  for (i = 1; i <= a[t]; i++)
    u |= a[105800 + a[t + i]];
  for (i = 1; i <= a[s]; i++)
    u |= ~a[105800 + a[s + i]];
  a[105900 + j] = u;
  while (1) {
    while ((a[105900 + j] & a[105800 + j]) != 0) {
      a[105800 + j] <<= 1;
      while ((a[105800 + j] & 8) != 0) {
        j++;
        while (a[105700 + j] != 0)
          j++;
        if (j >= start)
          return 0;
        a[105800 + j] <<= 1;
      }
    }
    if (j == 1) {
      if (inlive(bigno) != 0)
        return 26;
      a[105800 + j] <<= 1;
      while ((a[105800 + j] & 8) != 0) {
        j++;
        while (a[105700 + j] != 0)
          j++;
        if (j >= start)
          return 0;
        a[105800 + j] <<= 1;
      }
    } else {
      j--;
      while (a[105700 + j] != 0)
        j--;
      t = 103600 + 8 * j;
      s = 104200 + 8 * j;
      a[105800 + j] = 1;
      u = 0;
      for (i = 1; i <= a[t]; i++)
        u |= a[105800 + a[t + i]];
      for (i = 1; i <= a[s]; i++)
        u |= ~a[105800 + a[s + i]];
      a[105900 + j] = u;
    }
  }
}
