#!/usr/bin/env python3
"""User time of the cc.py and the gcc build of zeta.c, for the benchmark
n = 10, m = 100 and two larger cases."""

import os
import subprocess


def machine(n, m):
    """The cc.py build with n and m in the initializer."""
    x = 'build/zeta-%d-%d' % (n, m)
    src = open('zeta.c').read().replace('{10, 100}', '{%d, %d}' % (n, m), 1)
    open(x + '.c', 'w').write(src)
    subprocess.run(['python3', '-I', '../tools/cc.py', '--three-reg', x + '.c',
                    x + '.s'], check=True)
    subprocess.run(['as', '-o', x + '.o', x + '.s'], check=True)
    subprocess.run(['ld', '-static', '-T', '../machine/aarch64/link.ld',
                    '-o', x, 'build/wrapper.o', x + '.o'], check=True)
    for f in ('.c', '.s', '.o'):
        os.remove(x + f)
    return x


def user_time(cmd, runs):
    """User time per run: the minimum over 3 batches of the average of
    runs runs (the benchmark takes milliseconds)."""
    best = None
    for _ in range(3):
        total = 0.0
        for _ in range(runs):
            p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL)
            _, status, ru = os.wait4(p.pid, 0)
            assert os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0, cmd
            total += ru.ru_utime
        t = total / runs
        best = t if best is None else min(best, t)
    return best


for n, m, runs in ((10, 100, 50), (100, 1000, 3), (1000, 1000, 1)):
    x = machine(n, m)
    tc = user_time([x], runs)
    tg = user_time(['build/zeta-gcc', str(n), str(m)], runs)
    os.remove(x)
    print('n=%d m=%d: cc.py %.4f s, gcc -O2 %.4f s (ratio %.2f)'
          % (n, m, tc, tg, tc / tg if tg else 0))
