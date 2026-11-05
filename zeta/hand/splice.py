#!/usr/bin/env python3
"""Replace the function mpmul in the cc.py output by a hand-written one.

Usage: splice.py zeta.s mpmul-hand.s out.s
"""

import sys

src, rep, out = sys.argv[1:4]
s = open(src).read()
i = s.index('f_mpmul:\n')
j = s.index('\nf_', i + 1) + 1
open(out, 'w').write(s[:i] + open(rep).read() + s[j:])
