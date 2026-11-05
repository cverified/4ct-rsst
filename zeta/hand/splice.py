#!/usr/bin/env python3
"""Replace the function mpmul in the cc.py output by a hand-written one.

Usage: splice.py zeta.s mpmul-hand.s out.s

The hand-written code may only use registers that the compiled mpmul
clobbers anyway (callers keep values in the others): the fixed roles
x0-x8 and x30 of cc.py, the registers of the compiled mpmul, and the
base register x9 (read only, not checked).
"""

import re
import sys

src, rep, out = sys.argv[1:4]
s = open(src).read()
i = s.index('f_mpmul:\n')
j = s.index('\nf_', i + 1) + 1
hand = open(rep).read()


def regs(text):
    code = '\n'.join(l.split('//')[0] for l in text.split('\n'))
    return set(int(r) for r in re.findall(r'\bx(\d+)\b', code))


allowed = regs(s[i:j]) | set(range(9)) | {9, 30}
bad = regs(hand) - allowed
if bad:
    sys.exit('splice.py: %s uses %s, not clobbered by the compiled mpmul'
             % (rep, ', '.join('x%d' % r for r in sorted(bad))))
open(out, 'w').write(s[:i] + hand + s[j:])
