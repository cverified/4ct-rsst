#!/usr/bin/env python3
"""Print the result written by the machine-code zeta (raw 64-bit words
a[0] .. a[9 + m] on stdin) as "status e bits", like the gcc driver."""

import struct
import sys

raw = sys.stdin.buffer.read()
a = struct.unpack('<%dQ' % (len(raw) // 8), raw)
status, e, m = a[3], a[2], a[1]
bits = ''.join(str(b) for b in a[10:10 + m]) if status == 0 else ''
print(status, e, bits)
