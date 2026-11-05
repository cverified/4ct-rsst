#!/usr/bin/env python3
"""32-bit limbs (zeta.c) against 64-bit limbs (zeta64.c, with mulhi), each
compiled by cc.py and by gcc -O2: results checked against each other,
user time per run (minimum over 3 batches).

Usage: compare64.py (in zeta/, after make and make build/zeta64-gcc)
"""

import os
import subprocess


def machine(src, n, m):
    x = 'build/c-%s-%d-%d' % (src.split('.')[0], n, m)
    text = open(src).read().replace('{10, 100}', '{%d, %d}' % (n, m), 1)
    open(x + '.c', 'w').write(text)
    subprocess.run(['python3', '-I', '../tools/cc.py', x + '.c', x + '.s'],
                   check=True)
    subprocess.run(['as', '-o', x + '.o', x + '.s'], check=True)
    subprocess.run(['ld', '-static', '-T', '../machine/aarch64/link.ld',
                    '-o', x, 'build/wrapper.o', x + '.o'], check=True)
    for f in ('.c', '.s', '.o'):
        os.remove(x + f)
    return [x]


def result(cmd):
    out = subprocess.run(cmd, capture_output=True).stdout
    if cmd[0].startswith('build/c-'):
        out = subprocess.run(['python3', 'zbits.py'], input=out,
                             capture_output=True).stdout
    return out.decode().strip()


def user_time(cmd, runs):
    best = None
    for _ in range(3):
        total = 0.0
        for _ in range(runs):
            p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL)
            _, status, ru = os.wait4(p.pid, 0)
            total += ru.ru_utime
        best = total / runs if best is None else min(best, total / runs)
    return best


for n, m, runs in ((10, 100, 50), (100, 1000, 3), (1000, 1000, 1)):
    cmds = {'cc.py 32': machine('zeta.c', n, m),
            'cc.py 64': machine('zeta64.c', n, m),
            'gcc 32': ['build/zeta-gcc', str(n), str(m)],
            'gcc 64': ['build/zeta64-gcc', str(n), str(m)]}
    ref = result(cmds['gcc 32'])
    line = []
    for k, c in cmds.items():
        assert result(c) == ref, (k, result(c), ref)
        line.append('%s %.4f s' % (k, user_time(c, runs)))
    for k in ('cc.py 32', 'cc.py 64'):
        os.remove(cmds[k][0])
    print('n=%d m=%d: ' % (n, m) + ', '.join(line), flush=True)
