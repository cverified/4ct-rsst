#!/usr/bin/env python3
"""Compare intro/insubset.py with ARM_DECODE of hol/arm_rule.ml (evaluated
in HOL Light) on many instruction words: the code of the cc.py programs
(build/m/*.hol, zeta/build/zeta.hol), the intro samples, the programs of
hol/test.ml, neighbours of mul, udiv and adc, 4000 bit-flipped variants of
words in the subset and 1000 random words.  Exit status 1 on a
disagreement.  Takes a few minutes (it starts HOL Light with hol.sh).

Usage: decodecheck.py (from the top directory)
"""

import glob
import importlib.util
import os
import random
import re
import struct
import subprocess
import sys
import tempfile

spec = importlib.util.spec_from_file_location('ins', 'intro/insubset.py')
ins = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ins)

EXTRA = '''
  mul x1, x2, x3
  mul xzr, xzr, x30
  udiv x1, x2, x3
  udiv x30, xzr, x0
  madd x1, x2, x3, x4
  msub x1, x2, x3, xzr
  mneg x1, x2, x3
  umulh x1, x2, x3
  smulh x1, x2, x3
  umaddl x1, w2, w3, x4
  sdiv x1, x2, x3
  udiv w1, w2, w3
  mul w1, w2, w3
  lslv x1, x2, x3
  rorv x1, x2, x3
  adc x1, x2, x3
  adcs xzr, xzr, x30
  sbc x1, x2, x3
  sbcs x1, x2, x3
  adc w1, w2, w3
  ngc x1, x2
  cset x1, hs
  csinc x1, x2, x3, lo
'''


def assemble(text, d):
    src, obj, out = (os.path.join(d, f) for f in ('a.s', 'a.o', 'a.bin'))
    open(src, 'w').write(text)
    subprocess.run(['as', '-o', obj, src], check=True)
    subprocess.run(['objcopy', '-O', 'binary', '-j', '.text', obj, out],
                   check=True)
    raw = open(out, 'rb').read()
    return set(struct.unpack('<%dI' % (len(raw) // 4), raw))


def words():
    ws = set()
    for f in glob.glob('build/m/*.hol') + glob.glob('zeta/build/*.hol'):
        lines = open(f).read().split('\n')
        n = int(lines[2])
        ws |= set(int(x) for x in lines[3:3 + n])
    with tempfile.TemporaryDirectory() as d:
        for f in glob.glob('intro/*.s'):
            ws |= assemble(open(f).read(), d)
        test = open('hol/test.ml').read()
        for t in re.findall(r'\{\|(.*?)\|\}', test, re.S):
            ws |= assemble(t, d)
        ws |= assemble(EXTRA, d)
    random.seed(5)
    valid = sorted(w for w in ws if ins.decode(w))
    muts = set()
    while len(muts) < 4000:
        w = random.choice(valid)
        for _ in range(random.choice((1, 1, 2))):
            w ^= 1 << random.randrange(32)
        muts.add(w)
    return sorted(ws | muts | set(random.getrandbits(32)
                                  for _ in range(1000)))


def main():
    ws = words()
    os.makedirs('build/decodecheck', exist_ok=True)
    wfile = os.path.abspath('build/decodecheck/words.txt')
    rfile = os.path.abspath('build/decodecheck/hol.txt')
    open(wfile, 'w').write('\n'.join(map(str, ws)) + '\n')
    script = '''loadt "arm_tools.ml";;
let dc_words =
  let c = open_in "%s" in
  let rec go acc = match input_line c with
      l -> go (int_of_string l :: acc)
    | exception End_of_file -> close_in c; List.rev acc in
  go [];;
let dc_out = open_out "%s";;
List.iter (fun w ->
  let r = rhs (concl (ARM_EVAL_CONV (mk_comb(`ARM_DECODE`,
            mk_small_numeral w)))) in
  let k = match r with
      Const("NONE",_) -> "0"
    | Comb(Const("SOME",_),_) -> "1"
    | _ -> "?" in
  output_string dc_out (string_of_int w ^ " " ^ k ^ "\\n")) dc_words;;
close_out dc_out;;
''' % (wfile, rfile)
    subprocess.run(['hol.sh'], input=script, text=True, cwd='hol',
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    res = {}
    for line in open(rfile):
        w, k = line.split()
        res[int(w)] = k
    bad = 0
    for w in ws:
        mine = '1' if ins.decode(w) else '0'
        if res.get(w) != mine:
            bad += 1
            if bad <= 10:
                print('%08x: insubset.py %s, ARM_DECODE %s'
                      % (w, mine, res.get(w)))
    print('%d words, %d in the subset, %d disagreements'
          % (len(ws), sum(1 for w in ws if ins.decode(w)), bad))
    sys.exit(1 if bad or len(res) != len(ws) else 0)


main()
