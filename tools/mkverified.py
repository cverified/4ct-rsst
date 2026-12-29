#!/usr/bin/env python3
"""Write the C program whose machine code is proved correct in hol/: the
static array (of SIZE words) with the configurations as tables of
constraints between numbered edges as initializer, followed by the code.

Usage: mkverified.py SIZE out.c code.c edges

The file edges gets the numbering of the edges, a certificate for the proof
in hol/tables.ml that the tables are right: for every configuration, in the
order of the data, a line with its place in unavoidable.conf (from 0) and
the edges of the first table, and one with the edges of the second table.

The data are for every configuration, in the order of the ring size,

  r  m row_0 ... row_{m-1}  m' row'_0 ... row'_{m'-1}

and a 0 at the end.  The first table is for the tri-colourings of the free
completion, the second one for those modulo the contract (m' = 0 without
a contract).  The edges are numbered such that the edges of the ring are
0, ..., r - 1.  Row j has four bytes: k says that edge j < k has another
colour than edge k, 64 + k that it has the same colour, and 127 nothing."""

import sys
from rsstdata import configurations

WIDTH = 79


def triangles(r, rows):
    out = []
    for u, row in enumerate(rows, 1):
        pairs = list(zip(row, row[1:]))
        if u > r:
            pairs.append((row[-1], row[0]))
        for v, w in pairs:
            if u < v and u < w:
                out.append((u, v, w))
    return out


def edge(u, v):
    return (min(u, v), max(u, v))


def table(r, x, rows):
    """The edges in the order of their numbers and the rows of the table."""
    x = set(edge(u, v) for u, v in x)
    near = {}
    for u, row in enumerate(rows, 1):
        for v in row:
            if edge(u, v) not in x:
                near.setdefault(edge(u, v), set())
    for u, v, w in triangles(r, rows):
        es = [edge(u, v), edge(v, w), edge(w, u)]
        thick = [e for e in es if e in x]
        assert len(thick) <= 1
        rest = [e for e in es if e not in x]
        for e in rest:
            for f in rest:
                if e != f:
                    near[e].add((f, len(thick) == 1))
    ring = [edge(i, i % r + 1) for i in range(1, r + 1)]
    todo = [e for e in near if e not in ring]
    done = []
    while todo:
        def score(e):
            known = [f for f, _ in near[e] if f in done]
            same = sum(1 for f, s in near[e] if s and f in done)
            return (3 * same + len(known), len(near[e]), e)
        # the start: an edge with an edge of the same triangle after it
        e = max(todo, key=score)
        todo.remove(e)
        done.append(e)
    order = ring + done[::-1]
    num = {e: k for k, e in enumerate(order)}
    out = []
    for e in order:
        entries = [num[f] + (64 if s else 0) for f, s in near[e]
                   if num[f] > num[e]]
        entries.sort()
        assert len(entries) <= 4
        entries += [127] * (4 - len(entries))
        out.append(sum(k << (8 * i) for i, k in enumerate(entries)))
    assert len(order) <= 62
    return order, out


def data(conf):
    _, r, x, rows = conf
    e1, t1 = table(r, [], rows)
    e2, t2 = table(r, x, rows) if x else ([], [])
    return [r, len(t1)] + t1 + [len(t2)] + t2, e1, e2


def main():
    size, out, code, edges = sys.argv[1:5]
    confs = sorted(enumerate(configurations()), key=lambda c: c[1][1])
    numbers, cert = [], []
    for k, c in confs:
        words, e1, e2 = data(c)
        numbers += words
        cert.append([k] + [v for e in e1 for v in e])
        cert.append([v for e in e2 for v in e])
    numbers.append(0)
    with open(edges, 'w') as f:
        for line in cert:
            f.write(' '.join(map(str, line)) + '\n')
    assert len(numbers) < 100000
    text = ['static unsigned a[%d] = {' % int(size)]
    line = ''
    for k, x in enumerate(numbers):
        item = str(x) + (',' if k < len(numbers) - 1 else '')
        if line and len(line) + 1 + len(item) > WIDTH:
            text.append(line)
            line = ''
        line = item if not line else line + ' ' + item
    text += [line, '};']
    with open(out, 'w') as f:
        f.write('\n'.join(text) + '\n\n' + open(code).read())
    print(len(numbers), 'words of data')


if __name__ == '__main__':
    main()
