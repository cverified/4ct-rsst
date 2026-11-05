#!/usr/bin/env python3
"""Check the code on the chart: every code block of chart-body.tex
(except the shell commands and the hand encodings) must assemble and be
in the subset; the routines (pow, sdiv, isqrt) are run on many values against
Python.

Usage: blockcheck.py (in intro/, after make wrapper.o)
"""

import math
import os
import random
import re
import subprocess
import sys
import tempfile

# labels used by the blocks but defined elsewhere
STUBS = ['isset', 'less', 'overflow', 'borrow', 'case0', 'case1', 'pow2',
         'f', 'loop', 'halt']
M = 1 << 64


def blocks():
    s = open('chart-body.tex').read()
    out = []
    for b in re.findall(r'\\begin\{Verbatim\}\n(.*?)\\end\{Verbatim\}', s,
                        re.S):
        if 'as -o' in b or '0x54ffffa1' in b or '000000000101' in b or \
           '.global main' in b:
            continue
        out.append([line for line in b.splitlines()
                    if not line.strip().startswith('...')])
    return out


def assemble(lines, d, obj):
    src = os.path.join(d, 'b.s')
    defined = set(re.findall(r'^(\w+):', '\n'.join(lines), re.M))
    text = '  .text\n' + '\n'.join(lines) + '\n'
    text += ''.join('%s:\n' % x for x in STUBS if x not in defined)
    open(src, 'w').write(text)
    if subprocess.run(['as', '-o', obj, src]).returncode:
        return False
    r = subprocess.run(['python3', '-I', 'insubset.py', obj],
                       capture_output=True, text=True)
    if r.returncode:
        print(r.stdout, end='')
    return r.returncode == 0


def run_routine(lines, name, a, b, d):
    """The routine (a block starting with name:) on x1 = a, x2 = b."""
    src = os.path.join(d, 'r.s')
    text = '''  .text
  .global main
main:
  ldr x1, [x0]
  ldr x2, [x0, #8]
  adr x30, back
  b %s
back:
  b halt
''' % name + '\n'.join(lines) + '''
  .data
  .balign 8
  .global mem
mem:
  .quad %d, %d
''' % (a, b)
    open(src, 'w').write(text)
    obj, exe = os.path.join(d, 'r.o'), os.path.join(d, 'r')
    subprocess.run(['as', '-o', obj, src], check=True)
    subprocess.run(['ld', '-o', exe, 'wrapper.o', obj], check=True)
    return int(subprocess.run([exe], capture_output=True,
                              text=True).stdout)


def signed(x):
    return x - M if x >> 63 else x


def sdiv(a, b):
    q = abs(signed(a)) // abs(signed(b))
    return (-q if (signed(a) < 0) != (signed(b) < 0) else q) % M


EXPECT = {'pow': lambda a, b: pow(a, b, M),
          'sdiv': lambda a, b: sdiv(a, b) if b else None,
          'isqrt': lambda a, b: math.isqrt(a)}


def main():
    bad = 0
    random.seed(1)
    vals = [0, 1, 2, 3, 15, 16, 17, 2**32 - 1, 2**32, 2**63 - 1, 2**63,
            M - 1, M - 2] + \
        [random.getrandbits(random.choice((8, 32, 33, 63, 64)))
         for _ in range(12)]
    with tempfile.TemporaryDirectory() as d:
        bs = blocks()
        for k, b in enumerate(bs):
            if not assemble(b, d, os.path.join(d, 'b.o')):
                print('block %d does not assemble or is not in the subset'
                      % k)
                bad += 1
        runs = 0
        for b in bs:
            name = b[0].rstrip(':') if b and b[0].endswith(':') else None
            if name not in EXPECT:
                continue
            for a in vals:
                for c in random.sample(vals, 4):
                    want = EXPECT[name](a, c)
                    if want is None:
                        continue
                    runs += 1
                    got = run_routine(b, name, a, c, d)
                    if got != want:
                        print('%s(%d, %d) = %d, expected %d'
                              % (name, a, c, got, want))
                        bad += 1
    print('code blocks: %d assembled, routines %d runs, %s'
          % (len(bs), runs, 'ok' if bad == 0 else '%d problems' % bad))
    sys.exit(1 if bad else 0)


main()
