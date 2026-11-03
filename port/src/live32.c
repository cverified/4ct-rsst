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
  w = 4294967295;
  w <<= (colno & 1) << 5;
  if ((a[200000 + (colno >> 1)] & w) != 0) {
    a[200000 + (colno >> 1)] &= ~w;
    return 1;
  }
  return 0;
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
  return (a[200000 + (colno >> 1)] >> ((colno & 1) << 5)) & 4294967295;
}
