#!/usr/bin/env python3
"""Write chart-enc.tex: the encodings of the instructions of the subset
for the programmer's chart, after checking every bit pattern against the
GNU assembler (random operands, 30 per instruction) and the rule for
bitmask immediates (random masks).

Usage: encodings.py chart-enc.tex
"""

import os
import random
import struct
import subprocess
import sys
import tempfile

# (instruction as in the chart, bit pattern from bit 31 down to bit 0,
#  operand generator: returns the assembly text and the field values).
# Field letters: d n m t registers, i a immediates or offsets, h shift/16,
# o offset/8 or offset, r s N bitmask fields, c condition, 0/1 fixed bits.


def reg():
    return random.randrange(31)


def regz():
    return random.randrange(32)


def xr(k):
    return 'xzr' if k == 31 else 'x%d' % k


def mov_wide(name):
    def g():
        d, i, h = reg(), random.randrange(65536), random.randrange(4)
        return ('%s x%d, #%d, lsl #%d' % (name, d, i, 16 * h),
                dict(d=d, i=i, h=h))
    return g


def arith_imm(name, setflags):
    def g():
        d = regz() if setflags else reg()
        n, i = reg(), random.randrange(4096)
        return ('%s %s, x%d, #%d' % (name, xr(d), n, i), dict(d=d, n=n, i=i))
    return g


def three_reg(name):
    def g():
        d, n, m = regz(), regz(), regz()
        return ('%s %s, %s, %s' % (name, xr(d), xr(n), xr(m)),
                dict(d=d, n=n, m=m))
    return g


def bitmask(e, k, r):
    """The 64-bit value: elements of e bits, each k ones rotated right by
    r, and its fields N, immr, imms."""
    elem = (1 << k) - 1
    elem = ((elem >> r) | (elem << (e - r))) & ((1 << e) - 1)
    v = 0
    for j in range(64 // e):
        v |= elem << (e * j)
    imms = ((~(e - 1) << 1) & 0x3f) | (k - 1)
    return v, int(e == 64), r, imms


def random_bitmask():
    e = random.choice((2, 4, 8, 16, 32, 64))
    k = random.randrange(1, e)
    r = random.randrange(e)
    return bitmask(e, k, r)


def logic_imm(name, setflags):
    def g():
        d = regz() if setflags else reg()
        n = regz()
        v, big, r, s = random_bitmask()
        return ('%s %s, %s, #0x%x' % (name, xr(d), xr(n), v),
                dict(d=d, n=n, N=big, r=r, s=s))
    return g


def shift_reg(name):
    def g():
        d, n, m = regz(), regz(), regz()
        return ('%s %s, %s, %s' % (name, xr(d), xr(n), xr(m)),
                dict(d=d, n=n, m=m))
    return g


def ubfx():
    d, n = regz(), regz()
    lsb = random.randrange(64)
    w = random.randrange(1, 65 - lsb)
    return ('ubfx %s, %s, #%d, #%d' % (xr(d), xr(n), lsb, w),
            dict(d=d, n=n, r=lsb, s=lsb + w - 1))


def adr():
    d = regz()
    off = random.randrange(-(1 << 20), 1 << 20)
    return ('adr %s, .%+d' % (xr(d), off),
            dict(d=d, a=off & 3, i=(off >> 2) & 0x7ffff))


def branch():
    off = 4 * random.randrange(-(1 << 25), 1 << 25)
    return 'b .%+d' % off, dict(i=(off >> 2) & 0x3ffffff)


def bcond():
    off = 4 * random.randrange(-(1 << 18), 1 << 18)
    c = random.randrange(4)
    return ('b.%s .%+d' % (('eq', 'ne', 'hs', 'lo')[c], off),
            dict(c=c, i=(off >> 2) & 0x7ffff))


def br():
    n = regz()
    return 'br %s' % xr(n), dict(n=n)


def load_store(name):
    def g():
        t, n, o = regz(), reg(), random.randrange(4096)
        return ('%s %s, [x%d, #%d]' % (name, xr(t), n, 8 * o),
                dict(t=t, n=n, o=o))
    return g


def load_store_u(name):
    def g():
        t, n, o = regz(), reg(), random.randrange(-256, 256)
        return ('%s %s, [x%d, #%d]' % (name, xr(t), n, o),
                dict(t=t, n=n, o=o & 0x1ff))
    return g


ROWS = [
    ('movz d, #i, lsl #16h', '110100101hhiiiiiiiiiiiiiiiiddddd',
     mov_wide('movz')),
    ('movk d, #i, lsl #16h', '111100101hhiiiiiiiiiiiiiiiiddddd',
     mov_wide('movk')),
    ('add d, n, #i', '1001000100iiiiiiiiiiiinnnnnddddd',
     arith_imm('add', False)),
    ('adds d, n, #i', '1011000100iiiiiiiiiiiinnnnnddddd',
     arith_imm('adds', True)),
    ('sub d, n, #i', '1101000100iiiiiiiiiiiinnnnnddddd',
     arith_imm('sub', False)),
    ('subs d, n, #i', '1111000100iiiiiiiiiiiinnnnnddddd',
     arith_imm('subs', True)),
    ('add d, n, m', '10001011000mmmmm000000nnnnnddddd', three_reg('add')),
    ('adds d, n, m', '10101011000mmmmm000000nnnnnddddd', three_reg('adds')),
    ('sub d, n, m', '11001011000mmmmm000000nnnnnddddd', three_reg('sub')),
    ('subs d, n, m', '11101011000mmmmm000000nnnnnddddd', three_reg('subs')),
    ('and d, n, m', '10001010000mmmmm000000nnnnnddddd', three_reg('and')),
    ('orr d, n, m', '10101010000mmmmm000000nnnnnddddd', three_reg('orr')),
    ('eor d, n, m', '11001010000mmmmm000000nnnnnddddd', three_reg('eor')),
    ('ands d, n, m', '11101010000mmmmm000000nnnnnddddd', three_reg('ands')),
    ('and d, n, #b', '100100100Nrrrrrrssssssnnnnnddddd',
     logic_imm('and', False)),
    ('orr d, n, #b', '101100100Nrrrrrrssssssnnnnnddddd',
     logic_imm('orr', False)),
    ('eor d, n, #b', '110100100Nrrrrrrssssssnnnnnddddd',
     logic_imm('eor', False)),
    ('ands d, n, #b', '111100100Nrrrrrrssssssnnnnnddddd',
     logic_imm('ands', True)),
    ('lsl d, n, m', '10011010110mmmmm001000nnnnnddddd', shift_reg('lsl')),
    ('lsr d, n, m', '10011010110mmmmm001001nnnnnddddd', shift_reg('lsr')),
    ('ubfm d, n, #r, #s', '1101001101rrrrrrssssssnnnnnddddd', ubfx),
    ('adr d, .+4i+a', '0aa10000iiiiiiiiiiiiiiiiiiiddddd', adr),
    ('b .+4i', '000101iiiiiiiiiiiiiiiiiiiiiiiiii', branch),
    ('b.cond .+4i', '01010100iiiiiiiiiiiiiiiiiii000cc', bcond),
    ('br n', '1101011000011111000000nnnnn00000', br),
    ('ldr t, [n, #8o]', '1111100101oooooooooooonnnnnttttt',
     load_store('ldr')),
    ('str t, [n, #8o]', '1111100100oooooooooooonnnnnttttt',
     load_store('str')),
    ('ldur t, [n, #o]', '11111000010ooooooooo00nnnnnttttt',
     load_store_u('ldur')),
    ('stur t, [n, #o]', '11111000000ooooooooo00nnnnnttttt',
     load_store_u('stur')),
]


def encode(pattern, fields):
    """The word for the pattern with the field values filled in (each
    field letter takes the bits of its value, highest first)."""
    assert len(pattern) == 32, pattern
    widths = {}
    for ch in pattern:
        if ch not in '01':
            widths[ch] = widths.get(ch, 0) + 1
    assert set(widths) == set(fields), (pattern, fields)
    pos = dict(widths)
    w = 0
    for ch in pattern:
        if ch in '01':
            bit = int(ch)
        else:
            pos[ch] -= 1
            assert fields[ch] < 1 << widths[ch], (pattern, fields)
            bit = (fields[ch] >> pos[ch]) & 1
        w = 2 * w + bit
    return w


def assemble(lines):
    with tempfile.TemporaryDirectory() as d:
        src, obj, out = (os.path.join(d, f) for f in ('a.s', 'a.o', 'a.bin'))
        open(src, 'w').write('\n'.join('  ' + l for l in lines) + '\n')
        subprocess.run(['as', '-o', obj, src], check=True)
        subprocess.run(['objcopy', '-O', 'binary', '-j', '.text', obj, out],
                       check=True)
        raw = open(out, 'rb').read()
    return struct.unpack('<%dI' % (len(raw) // 4), raw)


def check():
    random.seed(4)
    lines, expected = [], []
    for _, pattern, gen in ROWS:
        for _ in range(30):
            text, fields = gen()
            lines.append(text)
            expected.append(encode(pattern, fields))
    # the bitmask rule, also through mov (which as encodes as orr with xzr
    # when the value is a bitmask and not a movz/movn value)
    for _ in range(300):
        v, big, r, s = random_bitmask()
        lines.append('and x1, x2, #0x%x' % v)
        expected.append(encode('100100100Nrrrrrrssssssnnnnnddddd',
                               dict(d=1, n=2, N=big, r=r, s=s)))
    got = assemble(lines)
    bad = [(l, e, g) for l, e, g in zip(lines, expected, got) if e != g]
    for l, e, g in bad[:10]:
        print('%s: expected %08x, as gives %08x' % (l, e, g))
    if bad or len(got) != len(lines):
        sys.exit('encodings.py: %d mismatches' % len(bad))
    return len(lines)


def tex_pattern(pattern):
    """Groups of 4 bits, fixed bits plain, fields in italics."""
    out = []
    for k in range(0, 32, 4):
        group = ''
        for ch in pattern[k:k + 4]:
            if ch in '01':
                group += ch
            elif group.endswith('}') and group[-2] == ch:
                group = group[:-1] + ch + '}'
            else:
                group += '\\fld{%s}' % ch
        out.append(group)
    return '\\,'.join(out[:4]) + '\\,%\n  ' + '\\,'.join(out[4:])


def main():
    n = check()
    o = ['%% generated by encodings.py (checked against GNU as on %d '
         'instructions)' % n]
    for label, pattern, _ in ROWS:
        o.append('\\verb!%s! &\n  \\texttt{%s} \\\\'
                 % (label, tex_pattern(pattern)))
    open(sys.argv[1], 'w').write('\n'.join(o) + '\n')


if __name__ == '__main__':
    main()
