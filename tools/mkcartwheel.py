#!/usr/bin/env python3
"""Write the C program for (4.4): the static array (of SIZE words) with the
configurations, the rules and the case distinctions as initializer, followed
by the code.

Usage: mkcartwheel.py SIZE out.c code.c [slots]

slots: a file for hol/rsst_entry.ml, see certificate below.

Positions around the hub (n spokes, i from 0): spoke i, hat n + i between the
spokes i and i + 1, the vertices 2n + i, 3n + i and 4n + i over spoke i that
come after the hat n + i - 1, and the hub 5n.  An axle gives for every
position the set of possible degrees 5, ..., 11, 12 or more: bits 0, ..., 7."""

import os
import re
import sys
from rsstdata import configurations, rules, ROOT

WIDTH = 79
ANY = 255


def mask(lo, hi):
    return sum(1 << (k - 5) for k in range(lo, hi + 1))


# the configurations: degrees and walks through the triangles

def config(r, rows):
    inner = range(r + 1, len(rows) + 1)
    full, nxt, adj = {}, {}, set()
    for u, row in enumerate(rows, 1):
        for v, w in zip(row, row[1:] + (row[:1] if u > r else [])):
            full[u, v] = w
            if u > r and v > r and w > r:
                nxt[u, v] = w
        adj |= {(u, v) for v in row if u > r and v > r}
    assert all((u, v) in nxt or (v, u) in nxt for u, v in adj)
    deg = {u: len(rows[u - 1]) for u in inner}
    # start with an edge between vertices of high degree
    u, v = max(nxt, key=lambda e: (deg[e[0]], deg[e[1]]))
    num, tris, todo, extra = {u: 0, v: 1}, [], set(nxt), []

    def walk(x, y):
        z, d = full[x, y], 0
        if z not in num:
            if z > r:
                num[z], d = sum(1 for k in num if k > r), deg[z] - 4
            else:
                num[z], d = len(inner) + len(extra), 15
                extra.append(z)
        tris.append(num[x] | num[y] << 5 | num[z] << 10 | d << 15)
        for e in (x, y), (y, z), (z, x):
            todo.discard(e)

    while todo:
        known = [e for e in todo if e[0] in num and e[1] in num]
        old = [e for e in known if nxt[e] in num]
        if known:
            walk(*min(old or known, key=lambda e: (num[e[0]], num[e[1]])))
            continue
        # a vertex where only one vertex of the ring separates the parts
        x, y = min((x, y) for x, y in full if x in num and y in num and
                   full[x, y] <= r and full[x, y] not in num and
                   any(a in num and b not in num and b > r and
                       full[x, y] in (a, c, b) for (a, c), b in full.items()
                       if c in num or c == full[x, y]))
        z = full[x, y]
        walk(x, y)
        a, b = min((a, b) for (a, b), c in full.items() if z in (a, b) and
                   a in num and b in num and c > r and c not in num)
        walk(a, b)
    order = sorted(inner, key=num.get)
    pairs = [i | j << 5 for j, x in enumerate(order) for i, y in
             enumerate(order[:j]) if (x, y) not in adj]
    slots = [x for x in sorted(num, key=num.get)]
    return deg[u] - 4, deg[v] - 4, len(inner), tris, pairs, slots


# the vertices v_0, ..., v_16 of a rule as positions (j, i), j = 5: hub

def step(deg, u, v, forward):
    """The neighbour of u after v (before v); deg: known degrees of spokes."""
    tri = {}
    hub = (5, 0)
    for i in range(-6, 7):
        ts = [(hub, (0, i), (0, i - 1)), ((0, i - 1), (0, i), (1, i - 1))]
        if i in deg:
            fan = [(1, i - 1)] + [(j, i) for j in range(2, deg[i] - 3)] + \
                [(1, i)]
            ts += [(x, (0, i), y) for x, y in zip(fan, fan[1:])]
        for x, y, z in ts:
            for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
                if forward:
                    tri[b, a] = c
                else:
                    tri[b, c] = a
    return tri[u, v]


VU = {2: (0, 1), 3: (1, 0), 4: (0, 2), 5: (3, 0), 6: (2, 1), 7: (1, 3),
      8: (4, 2), 9: (3, 5), 10: (8, 2), 11: (3, 9), 12: (0, 4), 13: (0, 12),
      14: (5, 0), 15: (6, 1), 16: (15, 1)}


def outlet(rule, inward):
    mirrored, items = rule
    pos = {0: (0, 0), 1: (5, 0)} if inward else {0: (5, 0), 1: (0, 0)}
    deg, out = {}, []
    for k, lo, hi in items:
        if k > 1:
            a, b = VU[k]
            pos[k] = step(deg, pos[a], pos[b], not mirrored)
        j, i = pos[k]
        assert -4 <= i <= 4
        if j == 0 and lo == hi:
            deg[i] = lo
        out.append(mask(lo, hi) | j << 8 | (i + 4) << 12 | (j == 5) << 16)
    return out


# the presentations of the paper

def spoke(n, k):
    """From their positions 1, ..., 5n to 0, ..., 5n - 1."""
    return k - 1


def presentation(n):
    lines = open(ROOT + '/rsst/discharge/present%d' % n).read().split('\n')
    out, conds, seen = [], [], {}
    for no, l in enumerate(lines, 1):
        m = re.match(r' *L(\d+) ([CRHS]) *(.*)', l)
        if not m:
            continue
        lev, kind, rest = int(m[1]), m[2], m[3]
        if kind == 'C':
            p, c = map(int, rest.split())
            s = mask(c, 12) if c > 0 else mask(5, -c)
            # the number of a line stands for the case before it
            seen[no] = conds[:lev + 1]
            conds = conds[:lev] + [(p - 1, s)]
            out.append(1 << 28 | (p - 1) << 8 | s)
        elif kind == 'R':
            out.append(2 << 28)
        elif kind == 'H':
            hs = [tuple(map(int, t)) for t in
                  re.findall(r'\((-?\d+),(-?\d+),(-?\d+)\)', rest)]
            cover = [0] * (n + 1)
            for x, y, v in hs:
                cover[x] += 1
                cover[y] += 1
            out.append(2 << 28 | len(hs))
            for x, y, v in hs:
                w = 2 if x == y or cover[x] == 1 else 1
                out.append(1 << x - 1 | 1 << y - 1 | w << 16 |
                           (v + 1000) << 18)
        else:
            k, eps, level, line = map(int, rest.split())
            m = seen[line]
            # M has the spoke k + i at place i, or the spoke n - 1 - k - i
            x = k % n if eps == 0 else (n - 1 - k) % n
            out.append(3 << 28 | x | eps << 4 | len(m) << 5)
            out += [p << 8 | s for p, s in m]
    return out


def data():
    out = [0] * 163
    confs = [config(r, rows) for _, r, _, rows in configurations()]
    for a in range(1, 9):
        for b in range(1, 9):
            cs = [c for c in confs if c[0] == a and c[1] == b]
            out[16 * a + b] = len(out)
            for _, _, m, tris, pairs, _ in cs:
                out += [len(tris) + len(pairs) + 4, m, len(tris)] + tris + \
                    [len(pairs)] + pairs
            out.append(0)
    for k in 160, 161:
        out[k] = len(out)
        for r in rules():
            o = outlet(r, k == 160)
            out += [len(o)] + o
        out.append(0)
    out[162] = len(out)
    return out


def certificate(name):
    """For the proof: per configuration in the data its place in the list of
    all configurations and the vertices in the slots."""
    confs = [config(r, rows) for _, r, _, rows in configurations()]
    with open(name, 'w') as f:
        for c, k in sorted((c[:2], k) for k, c in enumerate(confs)):
            f.write(' '.join(map(str, [k] + confs[k][5])) + '\n')


def main():
    size, name, code = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    out = data()
    for n in range(5, 13):
        if n < 7:
            # one bound for all spokes together: 10 (n - 6)
            out += [2 << 28 | 1,
                    (1 << n) - 1 | 2 << 16 | 1000 + 10 * n - 60 << 18]
        elif n < 12:
            out += presentation(n)
        else:
            # 12 or more: the program does it by itself
            out.append(2 << 28)
    text, line = [], ' '
    for w in out:
        if len(line) + len(str(w)) + 2 > WIDTH:
            text.append(line)
            line = ' '
        line += ' %d,' % w
    text.append(line.rstrip(','))
    with open(name, 'w') as f:
        f.write('static unsigned a[%d] = {\n' % size)
        f.write('\n'.join(text) + '\n};\n\n')
        f.write(open(code).read())
    print(len(out), 'words of data')
    if len(sys.argv) > 4:
        certificate(sys.argv[4])


if __name__ == '__main__':
    main()
