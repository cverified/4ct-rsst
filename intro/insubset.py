#!/usr/bin/env python3
"""Check that the code of an object file is in the instruction subset.

Usage: insubset.py prog.o ...

The instructions are the .text section of each object file (assembled by
GNU as).  Each instruction word is decoded; words that are not one of
the forms of the subset are reported with their disassembly, and the exit
status is then 1.
"""

import os
import re
import struct
import subprocess
import sys
import tempfile


def field(w, lo, n):
    return (w >> lo) & ((1 << n) - 1)


def bit(w, k):
    return (w >> k) & 1 == 1


def hsb(x):
    """The index of the highest set bit of x (for x < 128)."""
    for k, bound in enumerate((2, 4, 8, 16, 32, 64)):
        if x < bound:
            return k
    return 6


def bitmasks_ok(n, imms, immr, imm):
    """Whether the fields N, imms, immr give a bitmask (for a logical
    immediate if imm, otherwise for ubfm)."""
    x = n * 64 + (63 - imms)
    if x < 2:
        return False
    length = hsb(x)
    s = imms % 2 ** length
    return not (imm and s == 2 ** length - 1)


def decode(w):
    """The kind of instruction of the word w, or None if w is not in the
    subset."""
    rd, rn = field(w, 0, 5), field(w, 5, 5)
    if bit(w, 31) and bit(w, 30) and field(w, 23, 6) == 37:
        return 'movz/movk'
    if bit(w, 31) and field(w, 23, 6) == 34 and not bit(w, 22) and \
       rn != 31 and (bit(w, 29) or rd != 31):
        return 'add/sub immediate'
    if bit(w, 31) and field(w, 24, 5) == 11 and field(w, 21, 3) == 0 and \
       field(w, 10, 6) == 0:
        return 'add/sub register'
    if bit(w, 31) and not bit(w, 30) and field(w, 21, 8) == 208 and \
       field(w, 10, 6) == 0:
        return 'adc/adcs'
    if bit(w, 31) and field(w, 24, 5) == 10 and field(w, 21, 3) == 0 and \
       field(w, 10, 6) == 0:
        return 'logical register'
    if bit(w, 31) and field(w, 23, 6) == 36 and \
       (field(w, 29, 2) == 3 or rd != 31):
        return 'logical immediate' if bitmasks_ok(
            field(w, 22, 1), field(w, 10, 6), field(w, 16, 6), True) \
            else None
    if field(w, 21, 11) == 1238 and field(w, 11, 5) == 4:
        return 'lsl/lsr register'
    if field(w, 21, 11) == 1240 and field(w, 10, 6) == 31:
        return 'mul'
    if field(w, 21, 11) == 1246 and field(w, 10, 6) == 31:
        return 'umulh'
    if field(w, 21, 11) == 1238 and field(w, 10, 6) == 2:
        return 'udiv'
    if bit(w, 31) and field(w, 29, 2) == 2 and field(w, 23, 6) == 38 and \
       bit(w, 22):
        return 'ubfm' if bitmasks_ok(
            1, field(w, 10, 6), field(w, 16, 6), False) else None
    if not bit(w, 31) and field(w, 24, 5) == 16:
        return 'adr'
    if field(w, 24, 8) == 84 and not bit(w, 4) and field(w, 0, 4) < 4:
        return 'b.cond'
    if field(w, 26, 6) == 5:
        return 'b'
    if field(w, 21, 11) == 1712 and field(w, 16, 5) == 31 and \
       field(w, 10, 6) == 0 and rd == 0:
        return 'br'
    if field(w, 24, 8) == 249 and field(w, 22, 2) < 2 and rn != 31:
        return 'ldr/str'
    if field(w, 24, 8) == 248 and field(w, 22, 2) < 2 and \
       not bit(w, 21) and field(w, 10, 2) == 0 and rn != 31:
        return 'ldur/stur'
    if field(w, 24, 8) == 248 and field(w, 22, 2) < 2 and bit(w, 21) and \
       field(w, 10, 6) == 30 and rn != 31:
        return 'ldr/str register'
    return None


def text_words(obj):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'text.bin')
        subprocess.run(['objcopy', '-O', 'binary', '-j', '.text', obj, out],
                       check=True)
        raw = open(out, 'rb').read()
    return struct.unpack('<%dI' % (len(raw) // 4), raw)


def disassembly(obj):
    """Offset -> disassembled instruction, from objdump."""
    out = subprocess.run(['objdump', '-d', '-j', '.text', obj], check=True,
                         capture_output=True, text=True).stdout
    lines = {}
    for line in out.splitlines():
        m = re.match(r'\s*([0-9a-f]+):\s+[0-9a-f]{8}\s+(.*)', line)
        if m:
            lines[int(m.group(1), 16)] = \
                ' '.join(m.group(2).split('//')[0].split())
    return lines


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__.strip())
    ok = True
    for obj in sys.argv[1:]:
        if not os.path.isfile(obj):
            sys.exit('%s: no such file' % obj)
        words = text_words(obj)
        bad = [k for k, w in enumerate(words) if decode(w) is None]
        if not bad:
            print('%s: all %d instructions in the subset' % (obj, len(words)))
            continue
        ok = False
        dis = disassembly(obj)
        for k in bad:
            print('%s: offset %d: %08x  %s: not in the subset'
                  % (obj, 4 * k, words[k], dis.get(4 * k, '?')))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
