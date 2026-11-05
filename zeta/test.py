#!/usr/bin/env python3
"""Compare the cc.py build (recompiled with n and m in the initializer)
and the gcc build of zeta.c (or of zeta64.c: test.py 64) with mpmath, for
many n and m."""

import os
import subprocess
import sys
import tempfile

import mpmath

CASES = ([(n, m) for n in (1, 2, 3, 10, 20, 50, 100, 127, 500)
          for m in (1, 7, 64, 100)] +
         [(10, m) for m in (2, 6, 200, 1000)] + [(1000, 300)])


def reference(n, m):
    mpmath.mp.prec = m + 200
    t = mpmath.zetazero(n).imag
    e = int(mpmath.floor(mpmath.log(t, 2))) + 1
    v = int(mpmath.floor(t * mpmath.mpf(2) ** (m - e)))
    return '0 %d %s' % (e, bin(v)[2:])


SRC, GCC = ('zeta64.c', 'build/zeta64-gcc') if sys.argv[1:] == ['64'] \
    else ('zeta.c', 'build/zeta-gcc')


def machine(n, m, d):
    src = open(SRC).read().replace('{10, 100}', '{%d, %d}' % (n, m), 1)
    c, s, o, x = (os.path.join(d, f) for f in ('z.c', 'z.s', 'z.o', 'z'))
    open(c, 'w').write(src)
    subprocess.run(['python3', '-I', '../tools/cc.py', c, s],
                   check=True)
    subprocess.run(['as', '-o', o, s], check=True)
    subprocess.run(['ld', '-static', '-T', '../machine/aarch64/link.ld',
                    '-o', x, 'build/wrapper.o', o], check=True)
    raw = subprocess.run([x], capture_output=True).stdout
    return subprocess.run(['python3', 'zbits.py'], input=raw,
                          capture_output=True).stdout.decode().strip()


def main():
    bad = 0
    with tempfile.TemporaryDirectory() as d:
        for n, m in CASES:
            ref = reference(n, m)
            got = {'cc.py': machine(n, m, d),
                   'gcc': subprocess.run([GCC, str(n), str(m)],
                                         capture_output=True, text=True)
                   .stdout.strip()}
            for k, v in got.items():
                if v != ref:
                    bad += 1
                    print('n=%d m=%d %s: %s, expected %s' % (n, m, k, v, ref))
    print('%s: %d cases, both builds: %d mismatches' % (SRC, len(CASES), bad))
    sys.exit(1 if bad else 0)


main()
