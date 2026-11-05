#!/usr/bin/env python3
"""Time zeta.c compiled by cc.py, with mpmul hand-written (subset and full
AArch64) spliced in, and the gcc build (user time per run, batches).

Usage: hand/timehand.py (in zeta/, after make)
"""

import os
import subprocess


def build(n, m, hand):
    x = 'build/t-%d-%d-%s' % (n, m, hand)
    src = open('zeta.c').read().replace('{10, 100}', '{%d, %d}' % (n, m), 1)
    open(x + '.c', 'w').write(src)
    subprocess.run(['python3', '-I', '../tools/cc.py', x + '.c', x + '.s'],
                   check=True)
    if hand != 'cc':
        subprocess.run(['python3', 'hand/splice.py', x + '.s',
                        'hand/mpmul-%s.s' % hand, x + '.s'], check=True)
    subprocess.run(['as', '-o', x + '.o', x + '.s'], check=True)
    subprocess.run(['ld', '-static', '-T', '../machine/aarch64/link.ld',
                    '-o', x, 'build/wrapper.o', x + '.o'], check=True)
    for f in ('.c', '.s', '.o'):
        os.remove(x + f)
    return [x]


def result(cmd):
    out = subprocess.run(cmd, capture_output=True).stdout
    if cmd[0].startswith('build/t-'):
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
    cmds = {h: build(n, m, h) for h in ('cc', 'subset', 'full')}
    cmds['gcc'] = ['build/zeta-gcc', str(n), str(m)]
    ref = result(cmds['gcc'])
    line = []
    for k in ('cc', 'subset', 'full', 'gcc'):
        assert result(cmds[k]) == ref, k
        line.append('%s %.4f s' % (k, user_time(cmds[k], runs)))
    for k in ('cc', 'subset', 'full'):
        os.remove(cmds[k][0])
    print('n=%d m=%d: ' % (n, m) + ', '.join(line))
