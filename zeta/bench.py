#!/usr/bin/env python3
"""User time of zeta.c (32-bit limbs) and zeta64.c (64-bit limbs, the
builtins mulhi and carry), each compiled by cc.py, by cc.py with mpmul
written by hand (hand/, in the subset and in full AArch64), by gcc and by
clang (-O2 and -O3); all results are checked against each other.  User
time per run: the minimum over 3 batches of the average of a batch.

Usage: bench.py [variant ...]   (in zeta/, after make; default: all)
"""

import os
import subprocess
import sys

CASES = ((10, 100, 50), (100, 1000, 3), (1000, 1000, 1))
SOURCES = {'32': ('zeta.c', 'driver.c', 'mpmul'),
           '64': ('zeta64.c', 'driver64.c', 'mpmul64')}
KINDS = ('cc', 'subset', 'full', 'gcc-O2', 'gcc-O3', 'clang-O2',
         'clang-O3')


def machine(bits, kind, n, m):
    """The cc.py build with n and m in the initializer, mpmul replaced by
    hand/<mpmul>-<kind>.s unless kind is cc (in the subset: cc.py --asm;
    full AArch64: spliced in by hand/splice.py)."""
    src, _, hand = SOURCES[bits]
    x = 'build/b%s-%s-%d-%d' % (bits, kind, n, m)
    text = open(src).read().replace('{10, 100}', '{%d, %d}' % (n, m), 1)
    open(x + '.c', 'w').write(text)
    asm = ['--asm', 'hand/%s-%s.s' % (hand, kind)] if kind == 'subset' \
        else []
    subprocess.run(['python3', '-I', '../tools/cc.py'] + asm +
                   [x + '.c', x + '.s'], check=True)
    if kind == 'full':
        subprocess.run(['python3', 'hand/splice.py', x + '.s',
                        'hand/%s-%s.s' % (hand, kind), x + '.s'],
                       check=True)
    subprocess.run(['as', '-o', x + '.o', x + '.s'], check=True)
    subprocess.run(['ld', '-static', '-T', '../machine/aarch64/link.ld',
                    '-o', x, 'build/wrapper.o', x + '.o'], check=True)
    for f in ('.c', '.s', '.o'):
        os.remove(x + f)
    return x


def compiled(bits, kind):
    _, driver, _ = SOURCES[bits]
    cc, opt = kind.split('-')
    x = 'build/b%s-%s' % (bits, kind)
    subprocess.run([cc, '-' + opt, '-std=gnu89', '-Wall', '-o', x, driver],
                   check=True)
    return x


def result(cmd):
    out = subprocess.run(cmd, capture_output=True, check=True).stdout
    if len(cmd) == 1:
        out = subprocess.run(['python3', 'zbits.py'], input=out,
                             capture_output=True, check=True).stdout
    return out.decode().strip()


def user_time(cmd, runs):
    best = None
    for _ in range(3):
        total = 0.0
        for _ in range(runs):
            p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL)
            _, status, ru = os.wait4(p.pid, 0)
            assert os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0, cmd
            total += ru.ru_utime
        best = total / runs if best is None else min(best, total / runs)
    return best


def main():
    variants = sys.argv[1:] or ['%s/%s' % (b, k) for b in SOURCES
                                for k in KINDS]
    binaries = {v: compiled(*v.split('/')) for v in variants
                if v.split('/')[1].startswith(('gcc', 'clang'))}
    print('%-12s' % 'n, m' + ''.join('%12s' % v for v in variants))
    for n, m, runs in CASES:
        ref = None
        line = '%-12s' % ('%d, %d' % (n, m))
        for v in variants:
            bits, kind = v.split('/')
            if v in binaries:
                cmd = [binaries[v], str(n), str(m)]
            else:
                cmd = [machine(bits, kind, n, m)]
            r = result(cmd)
            if ref is None:
                ref = r
            assert r == ref, (v, r, ref)
            line += '%12.4f' % user_time(cmd, runs)
            if v not in binaries:
                os.remove(cmd[0])
        print(line, flush=True)
    for x in binaries.values():
        os.remove(x)


main()
