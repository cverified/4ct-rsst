#!/usr/bin/env python3
# Turn the exported CV equations (Poly/ML SML) into the variants for
# the benchmark: SML (Poly/ML, MLton), CakeML and OCaml.
import re, sys

src, out = sys.argv[1], sys.argv[2]
text = open(src).read()

def sml(t):
  return t

def curry_pairs(t):
  # Pair (x, y) -> Pair (x) (y), with x and y split at the top-level comma
  out, i = [], 0
  while True:
    j = t.find('Pair (', i)
    if j < 0:
      out.append(t[i:])
      return ''.join(out)
    out.append(t[i:j])
    k, depth, comma = j + 5, 0, None
    while True:
      c = t[k]
      if c == '(':
        depth += 1
      elif c == ')':
        depth -= 1
        if depth == 0:
          break
      elif c == ',' and depth == 1:
        assert comma is None
        comma = k
      k += 1
    assert comma is not None
    x = curry_pairs(t[j + 6:comma].strip())
    y = curry_pairs(t[comma + 1:k].strip())
    out.append('Pair (%s) (%s)' % (x, y))
    i = k + 1

def cakeml(t):
  return curry_pairs(t.replace(':IntInf.int', ':int'))

def ocaml(t):
  t = re.sub(r'\(Num \((\d+):IntInf\.int\)\)', r'(Num (Z.of_int \1))', t)
  assert 'IntInf' not in t
  t = re.sub(r'\blet val\b', 'let', t)
  t = re.sub(r'\bend\b', '', t)
  t = re.sub(r'^fun (f0_)', r'let rec \1', t, flags=re.M)
  t = re.sub(r'^fun (check_)', r'let \1', t, flags=re.M)
  t = re.sub(r'^;$', ';;', t, flags=re.M)
  t = re.sub(r'\);$', ');;', t, flags=re.M)
  assert not re.search(r'^fun\b', t, flags=re.M)
  return t

conv = {'sml': sml, 'cml': cakeml, 'ml': ocaml}[out.rsplit('.', 1)[1]]
open(out, 'w').write(conv(text))
