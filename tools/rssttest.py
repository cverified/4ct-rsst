#!/usr/bin/env python3
"""Tests the definitions of hol/rsst.ml (as far as they can be executed) on
random internally 6-connected triangulations: the charges have sum 120, near a
vertex of positive charge a good configuration appears, and the projection
of its free completion is as in (3.3) and (3.4); (3.1) on small examples.

  rssttest.py [SECONDS [SEED]]"""

import collections, itertools, random, sys, time
from rsstdata import configurations, rules

def icosahedron(k):
  """The icosahedron with faces divided in k^2 triangles, as rows of
  neighbours in cyclic order."""
  p = (1 + 5 ** .5) / 2
  vs = [v for a in (-1, 1) for b in (-p, p)
        for v in ((0, a, b), (a, b, 0), (b, 0, a))]
  d2 = lambda u, v: sum((x - y) ** 2 for x, y in zip(u, v))
  adj = lambda u, v: abs(d2(u, v) - 4) < .01
  det = lambda a, b, c: (a[0] * (b[1] * c[2] - b[2] * c[1])
    - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]))
  tri = [(a, b, c) for a in vs for b in vs for c in vs
         if adj(a, b) and adj(b, c) and adj(a, c) and det(a, b, c) > 0]
  num = {}
  def pt(a, b, c, i, j):
    q = tuple(round(((k - i - j) * x + i * y + j * z) / k, 6) + 0.
              for x, y, z in zip(a, b, c))
    return num.setdefault(q, len(num))
  nxt = collections.defaultdict(dict)
  for a, b, c in tri:
    for i in range(k):
      for j in range(k - i):
        ts = [(pt(a, b, c, i, j), pt(a, b, c, i + 1, j),
               pt(a, b, c, i, j + 1))]
        if i + j < k - 1:
          ts.append((pt(a, b, c, i + 1, j), pt(a, b, c, i + 1, j + 1),
                     pt(a, b, c, i, j + 1)))
        for x, y, z in ts:
          nxt[x][y] = z
          nxt[y][z] = x
          nxt[z][x] = y
  return [row_from(nxt[v]) for v in range(len(num))]

def row_from(n):
  u = min(n)
  r = [u]
  while n[r[-1]] != u:
    r.append(n[r[-1]])
  assert len(r) == len(n)
  return r

def regions(rows):
  """The orbits of (u, v) -> (v, next at v after u)."""
  seen, out = set(), []
  for u in rows:
    for v in rows[u]:
      if (u, v) not in seen:
        o, d = [], (u, v)
        while d not in seen:
          seen.add(d)
          o.append(d)
          r = rows[d[1]]
          d = (d[1], r[(r.index(d[0]) + 1) % len(r)])
        out.append(o)
  return out

def components(vs, rows):
  left, n = set(vs), 0
  while left:
    n += 1
    todo = [left.pop()]
    while todo:
      for v in rows[todo.pop()]:
        if v in left:
          left.remove(v)
          todo.append(v)
  return n

def plane(rows):
  e = sum(len(r) for r in rows.values())
  iso = sum(not r for r in rows.values())
  return 2 * (len(rows) + len(regions(rows)) + iso) == \
         e + 4 * components(rows, rows)

def separates(rows, c):
  """Is the circuit c (3 to 5 vertices) a short circuit?"""
  left, sizes = set(range(len(rows))) - set(c), []
  while left:
    todo, k = [left.pop()], 1
    while todo:
      for v in rows[todo.pop()]:
        if v in left:
          left.remove(v)
          todo.append(v)
          k += 1
    sizes.append(k)
  return len(sizes) > 1 and (len(c) < 5 or min(sizes) > 1)

def flip(rows, a, b):
  """Replace the edge a b by the other diagonal, if that keeps the
  triangulation simple, with degrees >= 5, without short circuits."""
  ra, rb = rows[a], rows[b]
  if len(ra) < 6 or len(rb) < 6:
    return False
  c, d = ra[(ra.index(b) + 1) % len(ra)], ra[ra.index(b) - 1]
  if c in rows[d]:
    return False
  old = {v: list(rows[v]) for v in (a, b, c, d)}
  ra.remove(b)
  rb.remove(a)
  rows[c].insert(max_between(rows[c], a, b), d)
  rows[d].insert(max_between(rows[d], a, b), c)
  def paths(p):
    if p[-1] == d:
      yield p
    elif len(p) < 5:
      for v in rows[p[-1]]:
        if v not in p and not (len(p) == 1 and v == d):
          yield from paths(p + [v])
  for p in paths([c]):
    if separates(rows, p):
      for v in old:
        rows[v] = old[v]
      return False
  return True

def max_between(row, a, b):
  i, j = sorted((row.index(a), row.index(b)))
  return j if j == i + 1 else len(row)

def turn(rows, mirrored):
  k = -1 if mirrored else 1
  def t(u, v):
    r = rows[u]
    return r[(r.index(v) + k) % len(r)]
  return t

def applies(rows, rule, s, t):
  mirrored, items = rule
  f = turn(rows, mirrored)
  v = [s, t, f(s, t), f(t, s)]
  v += [f(s, v[2]), f(v[3], s), f(v[2], t), f(t, v[3])]
  v += [f(v[4], v[2]), f(v[3], v[5])]
  v += [f(v[8], v[2]), f(v[3], v[9]), f(s, v[4])]
  v += [f(s, v[12]), f(v[5], s), f(v[6], t)]
  v += [f(v[15], t)]
  return all(lo <= len(rows[v[i]]) and (hi == 12 or len(rows[v[i]]) <= hi)
             for i, lo, hi in items)

def appearance(rows, conf, u, i, v, mirrored):
  """The map of the free completion with u to v and the first neighbour of
  u to the i-th of v, on the interior and the ring, or None."""
  _, r, _, cr = conf
  f, todo = {u: v}, [(u, i)]
  done = {u}
  while todo:
    u, i = todo.pop()
    row, tr = cr[u - 1], rows[f[u]]
    if len(row) != len(tr):
      return None
    for j, w in enumerate(row):
      x = tr[(i + (-j if mirrored else j)) % len(tr)]
      if w in f and f[w] != x:
        if w > r:
          return None
        return 'ring'
      f[w] = x
      if w > r and w not in done:
        done.add(w)
        back = cr[w - 1].index(u)
        k = rows[x].index(f[u])
        todo.append((w, (k + (back if mirrored else -back)) % len(rows[x])))
  inner = [w for w in f if w > r]
  im = {f[w]: w for w in inner}
  if len(im) != len(inner):
    return None
  for w in inner:
    for x in rows[f[w]]:
      if x in im and im[x] not in cr[w - 1]:
        return None
  return f

def check_projection(rows, conf, f):
  """(3.3) and (3.4)"""
  _, r, _, cr = conf
  n = len(cr)
  deleted = {f[w] for w in range(r + 1, n + 1)}
  assert len(f) == n and not deleted & {f[i] for i in range(1, r + 1)}
  s = {i + 1: row for i, row in enumerate(cr)}
  tri = lambda t: frozenset(frozenset(d) for d in t)
  treg = {tri(o) for o in regions(dict(enumerate(rows)))}
  fin = [o for o in regions(s) if (1, 2) not in o]
  im = [tri([(f[a], f[b]) for a, b in o]) for o in fin]
  assert len(set(im)) == len(im) and set(im) <= treg
  assert {t for t in treg if any(d & deleted for d in t)} <= set(im)
  h = {v: [w for w in rows[v] if w not in deleted]
       for v in range(len(rows)) if v not in deleted}
  assert plane(h) and components(h, h) == 1
  hreg = regions(h)
  ring = [(f[i], f[i % r + 1]) for i in range(1, r + 1)]
  outer = [o for o in hreg if tri(o) not in treg or len(o) != 3]
  if not outer:
    outer = [o for o in hreg if set(o) in
             (set(ring), {(b, a) for a, b in ring})]
  assert len(outer) == 1 and len(outer[0]) == r
  o = outer[0]
  assert {tri(t) for t in hreg if t is not o} == \
         {t for t in treg if not any(d & deleted for d in t)}
  walk = ring if ring[0] in o and ring[1] in o and \
    o[(o.index(ring[0]) + 1) % r] == ring[1] else \
    [(b, a) for a, b in reversed(ring)]
  k = o.index(walk[0])
  assert o[k:] + o[:k] == walk

def tricolourings(rows, out):
  """All tri-colourings of the near-triangulation, as maps on the darts."""
  edges = [(u, v) for u in rows for v in rows[u] if u < v]
  tris = [o for o in regions(rows) if o is not out and set(o) != set(out)]
  assert all(len(o) == 3 for o in tris)
  by = collections.defaultdict(list)
  key = lambda d: (min(d), max(d))
  for o in tris:
    for d in o:
      by[key(d)].append([key(x) for x in o if key(x) != key(d)])
  k = {}
  def go(i):
    if i == len(edges):
      yield dict(k)
      return
    e = edges[i]
    for c in (-1, 0, 1):
      if all(k.get(x) != c for t in by[e] for x in t):
        k[e] = c
        yield from go(i + 1)
        del k[e]
  yield from go(0)

def matchings(es):
  """The non-crossing perfect matchings of the list es."""
  if not es:
    yield []
  for j in range(1, len(es), 2):
    for a in matchings(es[1:j]):
      for b in matchings(es[j + 1:]):
        yield [(es[0], es[j])] + a + b

def check_consistent(rows, start):
  """(3.1) for the near-triangulation with infinite region at the dart
  start; returns the ring size and the number of lifts."""
  out = [o for o in regions(rows) if start in o][0]
  r, key = len(out), lambda d: (min(d), max(d))
  lifts = {tuple(k[key(d)] for d in out) for k in tricolourings(rows, out)}
  assert lifts
  for c in lifts:
    for x in (-1, 0, 1):
      y, z = [w for w in (-1, 0, 1) if w != x]
      on = [i for i in range(r) if c[i] != x]
      def closed(m):
        for signs in itertools.product((y, z), repeat=len(m)):
          d = [x] * r
          for (i, j), s in zip(m, signs):
            d[i] = s
            d[j] = s if c[i] == c[j] else y + z - s
          if tuple(d) not in lifts:
            return False
        return True
      assert any(closed(m) for m in matchings(on)), (rows, c, x)
  return r, len(lifts)

def check_small():
  small = [({0: [1], 1: [0]}, (0, 1)),
           ({0: [1], 1: [0, 2], 2: [1, 3], 3: [2]}, (0, 1)),
           ({0: [1, 2, 3], 1: [0], 2: [0], 3: [0]}, (0, 1)),
           ({0: [1, 2], 1: [2, 0], 2: [0, 1]}, (0, 1)),
           ({0: [1, 2, 3], 1: [2, 0], 2: [0, 1], 3: [0]}, (0, 3)),
           ({0: [1, 2, 3, 4], 1: [2, 0], 2: [0, 1], 3: [4, 0], 4: [0, 3]},
            (1, 0))]
  res = []
  for rows, start in small:
    assert plane(rows) and components(rows, rows) == 1
    if any(start in o and len(o) == 3 for o in regions(rows)) and \
       len(rows) > 3:
      start = start[::-1]
    res.append(check_consistent(rows, start))
  confs = sorted(configurations(), key=lambda c: (c[1], len(c[3])))
  for _, r, _, cr in confs[:12]:
    res.append(check_consistent({i + 1: w for i, w in enumerate(cr)}, (1, 2)))
  return res

def check_contract(r, x, s, reg):
  """The ring is an induced circuit on the infinite region; the contract
  is sparse, has at most 4 edges and a triad if it has 4 (3.6)."""
  ring = {(i, i % r + 1) for i in range(1, r + 1)}
  assert [set(o) for o in reg if (1, 2) in o] == [ring]
  back = {(b, a) for a, b in ring}
  assert {(u, v) for u in s for v in s[u] if u <= r and v <= r} == ring | back
  xs = {d for a, b in x for d in ((a, b), (b, a))}
  assert len(x) <= 4 and len(xs) == 2 * len(x) and not xs & (ring | back)
  assert all(v in s[u] for u, v in xs)
  tris = [o for o in reg if (1, 2) not in o]
  assert all(sum(d in xs for d in o) <= 1 for o in tris)
  if len(x) == 4:
    ends = {u for u, _ in xs}
    faces = lambda v, e: any(v in {u for u, _ in o} and v not in e and
                             (e in o or (e[1], e[0]) in o) for o in tris)
    assert any(len(ends & set(s[v])) >= 3 and
               (len(s[v]) > 5 or not all(faces(v, e) for e in xs))
               for v in s if v > r)

def main():
  secs = float(sys.argv[1]) if len(sys.argv) > 1 else 40
  random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
  print('(3.1), ring sizes and numbers of lifts:', check_small())
  confs, rls = configurations(), rules()
  for _, r, x, cr in confs:
    s = {i + 1: row for i, row in enumerate(cr)}
    assert plane(s) and components(s, s) == 1
    reg = regions(s)
    assert [len(o) for o in reg if (1, 2) in o] == [r]
    assert all(len(o) == 3 for o in reg if (1, 2) not in o)
    check_contract(r, x, s, reg)
  # index: a vertex of maximal degree of each configuration
  start = collections.defaultdict(list)
  for c in confs:
    u = max(range(c[1] + 1, len(c[3]) + 1), key=lambda u: len(c[3][u - 1]))
    start[len(c[3][u - 1])].append((c, u))
  t0, stat = time.time(), collections.Counter()
  while time.time() - t0 < secs:
    rows = icosahedron(random.choice((2, 2, 3)))
    for _ in range(random.choice((0, 30, 100, 300))):
      a = random.randrange(len(rows))
      stat['flips'] += flip(rows, a, random.choice(rows[a]))
    assert plane(dict(enumerate(rows)))
    n = [10 * (6 - len(r)) for r in rows]
    for s, r in enumerate(rows):
      for t in r:
        for rule in rls:
          if applies(rows, rule, s, t):
            n[t] += 1
            n[s] -= 1
            stat['passes'] += 1
    assert sum(n) == 120
    stat['triangulations'] += 1
    for v in range(len(rows)):
      if n[v] <= 0:
        continue
      stat['positive, degree %d' % len(rows[v])] += 1
      near = {v} | set(rows[v]) | {x for w in rows[v] for x in rows[w]}
      found = None
      for x in near:
        for c, u in start[len(rows[x])]:
          for i in range(len(rows[x])):
            for m in (False, True):
              f = appearance(rows, c, u, i, x, m)
              if f == 'ring':
                stat['ring conflicts'] += 1
              elif f and set(f[w] for w in f if w > c[1]) <= near:
                found = c, f
                break
            if found: break
          if found: break
        if found: break
      assert found, (v, rows)
      check_projection(rows, *found)
  print(dict(stat))

if __name__ == '__main__':
  main()
