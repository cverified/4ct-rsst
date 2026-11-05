#!/usr/bin/env python3
"""Write the generated parts of the programmer's chart: chart-enc.tex (the
encoding of each instruction), chart-fmt.tex (the bit layout of each
instruction format) and chart-ascii.tex (an ASCII table).  First every
bit pattern is checked against the GNU assembler (random operands, 30 per
instruction), as is the rule for bitmask immediates (random masks), and
every instruction is checked to fit exactly one of the formats.

Usage: chartgen.py (writes the files in the current directory)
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


def load_store_r(name):
    def g():
        t, n, m = regz(), reg(), regz()
        return ('%s %s, [x%d, %s, lsl #3]' % (name, xr(t), n, xr(m)),
                dict(t=t, n=n, m=m))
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
    ('adc d, n, m', '10011010000mmmmm000000nnnnnddddd', three_reg('adc')),
    ('adcs d, n, m', '10111010000mmmmm000000nnnnnddddd', three_reg('adcs')),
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
    ('mul d, n, m', '10011011000mmmmm011111nnnnnddddd', three_reg('mul')),
    ('umulh d, n, m', '10011011110mmmmm011111nnnnnddddd',
     three_reg('umulh')),
    ('udiv d, n, m', '10011010110mmmmm000010nnnnnddddd', three_reg('udiv')),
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
    ('ldr t, [n, m, lsl#3]', '11111000011mmmmm011110nnnnnttttt',
     load_store_r('ldr')),
    ('str t, [n, m, lsl#3]', '11111000001mmmmm011110nnnnnttttt',
     load_store_r('str')),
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
        sys.exit('chartgen.py: %d mismatches' % len(bad))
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


# The instruction formats: (label for \ref, title, instructions, fields
# from bit 31 down, note).  A field is fixed bits ('100010') or a name and
# a width ('imm12:12').

FORMATS = [
    ('mw', 'Move wide', 'movz movk',
     '1|opc:2|100101|hw:2|imm16:16|Rd:5',
     'opc: 10 movz, 11 movk; the shift is 16 hw.'),
    ('asi', 'Add/subtract (immediate)', 'add sub adds subs cmp cmn',
     '1|op:1|S:1|100010|0|imm12:12|Rn:5|Rd:5',
     'op: 0 add, 1 sub; S: 1 sets the flags.'),
    ('asr', 'Add/subtract (register)', 'add sub adds subs cmp',
     '1|op:1|S:1|01011|000|Rm:5|000000|Rn:5|Rd:5',
     'op and S as above.'),
    ('adc', 'Add with carry', 'adc adcs',
     '1|0|S:1|11010000|Rm:5|000000|Rn:5|Rd:5',
     'S: 1 sets the flags; adds C to the sum.'),
    ('lr', 'Logical (register)', 'and orr eor ands tst mov',
     '1|opc:2|01010|000|Rm:5|000000|Rn:5|Rd:5',
     'opc: 00 and, 01 orr, 10 eor, 11 ands.'),
    ('li', 'Logical (immediate)', 'and orr eor ands tst',
     '1|opc:2|100100|N:1|immr:6|imms:6|Rn:5|Rd:5',
     'opc as above; N, immr, imms: the bitmask.'),
    ('dp2', 'Two sources', 'lsl lsr udiv',
     '1|0011010110|Rm:5|opc:6|Rn:5|Rd:5',
     'opc: 001000 lsl, 001001 lsr, 000010 udiv.'),
    ('mul', 'Multiply', 'mul umulh',
     '10011011|op:3|Rm:5|0|11111|Rn:5|Rd:5',
     'op: 000 mul (madd with xzr), 110 umulh.'),
    ('bf', 'Bit field', 'ubfm (lsl lsr \\# ubfx ubfiz)',
     '1|10|100110|1|immr:6|imms:6|Rn:5|Rd:5',
     'See Aliases for immr and imms.'),
    ('adr', 'Address', 'adr',
     '0|lo:2|10000|immhi:19|Rd:5',
     'Distance in bytes: 4 immhi + lo.'),
    ('b', 'Branch', 'b',
     '0|00101|imm26:26',
     'Distance in bytes: 4 imm26.'),
    ('bc', 'Conditional branch', 'b.eq b.ne b.hs b.lo',
     '01010100|imm19:19|0|cond:4',
     'cond: 0000 eq, 0001 ne, 0010 hs, 0011 lo; distance 4 imm19.'),
    ('br', 'Branch to register', 'br',
     '1101011000011111000000|Rn:5|00000', ''),
    ('ls', 'Load/store (unsigned offset)', 'ldr str',
     '11111001|opc:2|imm12:12|Rn:5|Rt:5',
     'opc: 00 str, 01 ldr; offset 8 imm12.'),
    ('lsu', 'Load/store (unscaled offset)', 'ldur stur',
     '11111000|opc:2|0|imm9:9|00|Rn:5|Rt:5',
     'opc as above; offset imm9 (two\'s complement).'),
    ('lsx', 'Load/store (register offset)', 'ldr str',
     '11111000|opc:2|1|Rm:5|011110|Rn:5|Rt:5',
     'opc as above; address Rn + 8 Rm.'),
]


# the chart continues the formats on the next panel from this one
SPLIT = 'adr'


def fields(spec):
    """The fields of a format as (name or None, width, fixed bits)."""
    out = []
    for tok in spec.split('|'):
        if ':' in tok:
            name, w = tok.split(':')
            out.append((name, int(w), None))
        else:
            out.append((None, len(tok), tok))
    assert sum(w for _, w, _ in out) == 32, spec
    return out


REGLETTER = {'Rd': 'd', 'Rt': 't', 'Rn': 'n', 'Rm': 'm'}


def matches(spec, pattern):
    """Whether the pattern of an instruction fits the format: the same
    fixed bits, and register fields in the same places."""
    pos = 0
    for name, w, bits in fields(spec):
        part = pattern[pos:pos + w]
        if bits is not None and part != bits:
            return False
        if name in REGLETTER and part != REGLETTER[name] * w:
            return False
        pos += w
    return True


def check_formats():
    used = set()
    for label, pattern, _ in ROWS:
        fits = [f[0] for f in FORMATS if matches(f[3], pattern)]
        if len(fits) != 1:
            sys.exit('chartgen.py: %s fits the formats %s' % (label, fits))
        used.add(fits[0])
    unused = [f[0] for f in FORMATS if f[0] not in used]
    if unused:
        sys.exit('chartgen.py: unused formats %s' % unused)


def tex_format(label, title, instrs, spec, note):
    fs = fields(spec)
    nums, cells = [], []
    hi = 31
    for k, (name, w, bits) in enumerate(fs):
        lo = hi - w + 1
        # the highest bit of each field, and bit 0 at the end
        num = '%d' % hi if lo > 0 or w == 1 else '%d\\hfill 0' % hi
        nums.append('\\multicolumn{%d}{p{%d\\fmtbit}}{\\fmtnum %s}'
                    % (w, w, num))
        # \fmtc{width}{left rule}{right rule}{number of rules}{text}
        left = '|' if k == 0 else ''
        if bits is None:
            size = '\\fmtsmall' if w == 1 else '\\fmtlabel'
            cells.append('\\fmtc{%d}{%s}{|}{%d}{%s %s}'
                         % (w, left, len(left) + 1, size, name))
        else:
            for j, b in enumerate(bits):
                l = left if j == 0 else ''
                r = '|' if j == len(bits) - 1 else ''
                cells.append('\\fmtc{1}{%s}{%s}{%d}{\\fmtlabel %s}'
                             % (l, r, len(l + r), b))
        hi = lo - 1
    o = ['\\fmthead{%s}{%s}{%s}' % (label, title, instrs),
         '{\\setlength{\\tabcolsep}{0pt}%',
         '\\begin{tabular}{@{}*{32}{p{\\fmtbit}}@{}}']
    o += [n + ' &' for n in nums[:-1]] + [nums[-1] + ' \\\\', '\\hline']
    o += [c + ' &' for c in cells[:-1]] + [cells[-1] + ' \\\\', '\\hline']
    o += ['\\end{tabular}}', '\\fmtnote{%s}' % note, '']
    return o


def tex_ascii():
    """Rows 2-7 of the ASCII table: the printable characters."""
    o = ['{\\setlength{\\tabcolsep}{0pt}%',
         '\\begin{tabular}{@{}>{\\raggedright\\arraybackslash}'
         'p{0.04\\linewidth}%',
         '  *{16}{>{\\centering\\arraybackslash}p{0.058\\linewidth}}@{}}']
    head = ['\\texttt{%x}' % c for c in range(16)]
    o += ['  & ' + ' & '.join(head[k:k + 4]) for k in range(0, 16, 4)]
    o[-1] += ' \\\\'
    for row in range(2, 8):
        cells = []
        for col in range(16):
            c = 16 * row + col
            if c == 0x20:
                cells.append('\\textsc{sp}')
            elif c == 0x7f:
                cells.append('\\textsc{del}')
            else:
                cells.append('\\asc{%02X}' % c)
        o.append('\\texttt{%x}' % row)
        o += ['  & ' + ' & '.join(cells[k:k + 4]) for k in range(0, 16, 4)]
        o[-1] += ' \\\\'
    o[-1] = o[-1][:-len(' \\\\')]
    o.append('\\end{tabular}}')
    return o


def main():
    n = check()
    check_formats()
    o = ['%% generated by chartgen.py (checked against GNU as on %d '
         'instructions)' % n]
    for label, pattern, _ in ROWS:
        o.append('\\verb!%s! &\n  \\texttt{%s} \\\\'
                 % (label, tex_pattern(pattern)))
    open('chart-enc.tex', 'w').write('\n'.join(o) + '\n')
    o = ['% generated by chartgen.py (the formats fit the checked '
         'encodings)', '']
    for f in FORMATS:
        if f[0] == SPLIT:
            o += ['\\fmtsplit', '']
        o += tex_format(*f)
    open('chart-fmt.tex', 'w').write('\n'.join(o))
    o = ['% generated by chartgen.py',
         '\\providecommand{\\asc}[1]{\\texttt{\\char"#1}}'] + tex_ascii()
    open('chart-ascii.tex', 'w').write('\n'.join(o) + '\n')


if __name__ == '__main__':
    main()
