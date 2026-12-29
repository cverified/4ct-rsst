#!/usr/bin/env python3
"""Print the calls of the decompiler for hol/cartprog.ml from the assembly of
the discharging program: where every function is and where its frame is.

Usage: cartprog.py build/m/cartwheel.s build/m/cartwheel.hol"""

import re
import sys

ARGS = {'halve': 3, 'outlets': 3, 'degrees': 2, 'triangle': 3, 'match': 4,
        'entries': 3, 'flows': 2, 'leaf': 1, 'bound': 3, 'charges': 3,
        'symmetry': 3, 'cases': 1}


def main():
    n, funs, frame, calls, end = 0, [], {}, {}, None
    for line in open(sys.argv[1]):
        s = line.split('//')[0].strip()
        if m := re.match(r'f_(\w+):', s):
            funs.append((m[1], n))
        if s == '' or s.startswith('.') or s.endswith(':'):
            continue
        name = funs[-1][0] if funs else ''
        if m := re.match(r'sub x10, x10, #(\d+)', s):
            frame[name] = int(m[1])
        if m := re.match(r'b f_(\w+)', s):
            calls.setdefault(m[1], set()).add(name)
        n += 1
    size, flag = [int(x) for x in open(sys.argv[2]).read().split()[:2]]
    at = {'main': 8 * size}
    for name, _ in reversed(funs):
        if name == 'main':
            continue
        places = {at[f] - frame.get(f, 0) for f in calls[name]}
        if name in frame:
            assert len(places) == 1, name
        at[name] = min(places)
    print('(* size, flag, instructions: %d %d %d *)' % (size, flag, n))
    ends = [k for _, k in funs[1:]] + [n]
    for (name, k), e in zip(funs, ends):
        args = ';'.join(str(r) for r in [0, 2, 3, 4][:ARGS.get(name, 0)])
        fr = '(Some `%d`)' % at[name] if name in frame else 'None'
        ml = 'cw_main' if name == 'main' else name
        print('let %s_sim,%s_defs =\n  cw_decompile "cw_%s" %d %d [%s] %s;;\n'
              % (ml, ml, name, k, e - k, args, fr))


main()
