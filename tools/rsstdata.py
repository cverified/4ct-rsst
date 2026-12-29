#!/usr/bin/env python3
"""Reads the data of the RSST proof: the 633 good configurations and the
discharging rules."""

import os

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')

def configurations(file=ROOT + '/rsst/reduce/unavoidable.conf'):
  """[(name, r, X, rows)]: the free completion with vertices 1, ..., n of
  which 1, ..., r are the ring; rows[i - 1] the neighbours of i clockwise
  (for a ring vertex from i + 1 to i - 1); X the contract, as edges."""
  tok = [l.split() for l in open(file)]
  out, i = [], 0
  while i < len(tok):
    if not tok[i]:
      i += 1
      continue
    name = tok[i][0]
    n, r = int(tok[i + 1][0]), int(tok[i + 1][1])
    x = [int(t) for t in tok[i + 2]]
    ends = x[1:]
    assert len(ends) == 2 * x[0]
    rows = []
    for k in range(1, n + 1):
      row = [int(t) for t in tok[i + 2 + k]]
      assert row[0] == k and row[1] == len(row) - 2
      rows.append(row[2:])
    out.append((name, r, list(zip(ends[::2], ends[1::2])), rows))
    i += 3 + n
    while i < len(tok) and tok[i]:
      i += 1
  assert len(out) == 633
  return out

def rules(file=ROOT + '/rsst/discharge/rules'):
  """[(mirrored, [(i, lo, hi)])]: the degree of v_i is between lo and hi,
  hi = 12 meaning no upper bound."""
  bound = lambda c: 12 if c == '9' else int(c)
  pair = lambda s: (int(s[0]), bound(s[-1]))
  lines = [l.split() for l in open(file)]
  lines = [l for l in lines if l and l[0] != '#']
  out, i = [], 0
  while i < len(lines):
    number, rest = int(lines[i][0]), lines[i][1:]
    assert number == len(out) + 1
    i += 1
    if rest == ['invert']:
      out.append((True, out[-1][1]))
      continue
    items = [(0,) + pair(rest[0]), (1,) + pair(rest[1])]
    if i < len(lines) and len(lines[i]) % 2 == 0 and lines[i][1] != 'invert' \
       and int(lines[i][0]) != number + 1:
      t = lines[i]
      items += [(int(a),) + pair(b) for a, b in zip(t[::2], t[1::2])]
      i += 1
    out.append((False, items))
  return out

if __name__ == '__main__':
  print(len(configurations()), 'configurations')
  for k, (m, items) in enumerate(rules()):
    print(k + 1, 'mirrored' if m else '', items)
