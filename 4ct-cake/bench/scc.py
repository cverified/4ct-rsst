#!/usr/bin/env python3
# Split the one `fun ... and ...` group of the exported equations into its
# strongly connected components (of the call graph), in dependency order.
import re, sys

text = open(sys.argv[1]).read()
head, rest = text.split('\nfun f0_', 1)
group, tail = ('fun f0_' + rest).split('\n;\n', 1)
# blocks: optional comment line followed by the definition
parts = re.split(r'\n(?=\(\* [^\n]*\*\)\n(?:fun|and) f\d+_)', '\n' + group)
blocks = {}
for p in parts:
  p = p.strip('\n')
  if not p:
    continue
  m = re.search(r'^(?:fun|and) (f(\d+)_\S*)', p, flags=re.M)
  blocks[int(m.group(2))] = re.sub(r'^(fun|and) ', '', p, count=1, flags=re.M)
calls = {i: set(int(x) for x in re.findall(r'\bf(\d+)_', b)) - set()
         for i, b in blocks.items()}
for i in calls:
  calls[i].discard(i) if False else None
# Tarjan
index, low, onstack, stack, sccs, counter = {}, {}, set(), [], [], [0]
sys.setrecursionlimit(10000)
def strong(v):
  index[v] = low[v] = counter[0]; counter[0] += 1
  stack.append(v); onstack.add(v)
  for w in sorted(calls[v]):
    if w not in index:
      strong(w); low[v] = min(low[v], low[w])
    elif w in onstack:
      low[v] = min(low[v], index[w])
  if low[v] == index[v]:
    c = []
    while True:
      w = stack.pop(); onstack.discard(w); c.append(w)
      if w == v:
        break
    sccs.append(sorted(c))
for v in sorted(blocks):
  if v not in index:
    strong(v)
out = [head]
for c in sccs:  # Tarjan emits SCCs callees first
  defs = []
  for k, i in enumerate(c):
    b = blocks[i]
    kw = 'fun ' if k == 0 else 'and '
    b = re.sub(r'^(f%d_)' % i, kw + r'\1', b, count=1, flags=re.M)
    defs.append(b)
  out.append('\n\n'.join(defs) + '\n;\n')
out.append(tail)
open(sys.argv[2], 'w').write('\n'.join(out))
print(len(sccs), 'components, sizes', sorted((len(c) for c in sccs), reverse=True)[:8], file=sys.stderr)
