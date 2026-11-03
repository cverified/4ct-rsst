I want to port the reducibility C program for the 4CT proof
by RSST to a small subset of C.  Or rather: two subsets of C,
a 32 bit and a 64 bit variant.  The only datatype in this
subset is "unsigned" and the only memory is local variables
of functions and one large static array.  That static array
may have an initializer (this is how the input data, i.e.,
the configurations, get into the program).  I have more
plans after, but for now I would like to know the runtimes
of the original program and the 32- and 64-bit ports.
The ports should be spartan: no comments or input/output,
the program just should do the check.

Of the two RSST programs (reducibility and unavoidability)
only the reducibility one, reduce.c, is of interest for now:
it is the heavy one.

For understanding how the program works there are two
papers by RSST: a shorter published one (ERA-AMS 1996, 9
pages) and a longer one with more details (JCTB 1997, 43
pages).  Besides these there is the documentation of the
program itself (reduce.tex, arXiv:1401.6481) and a survey
by Thomas (Notices AMS 1998, 26 pages).  All of this,
the original programs and their data are in rsst/.

# Communication

Open questions for the user go in REMARKS.md, each followed
by "Answer:"; the user answers there.  REMARKS.md contains
_only_ open questions: no summaries or notes (those go in
this file).  Once a question is answered, move the decision
into this file and remove the question; when no questions
are left, remove REMARKS.md.

# Decisions (answers of the user)

- Recursion is allowed in the subset, local arrays are not.
- The straight port is one source for both variants, written
  with `unsigned`; the 64-bit variant is compiled with
  `-Dunsigned='unsigned long'`.  When optimizing later, the
  two variants may diverge.
- First a straight port, then see whether it can be made
  faster (e.g., by packing `live`).
- The PDFs and unavoidable.conf are in git (they won't
  change).

# Sources (in rsst/)

- rsst/reduce/reduce.c, rsst/reduce/unavoidable.conf: from
  https://people.math.gatech.edu/~thomas/OLDFTP/four/ (needs
  a browser User-Agent for curl, otherwise 403); identical to
  the ancillary files of arXiv:1401.6481.
- rsst/reduce/reduce.tex: source of arXiv:1401.6481, the
  documentation of reduce.c.
- rsst/papers/rsst-era-1996.pdf: ERA-AMS 2 (1996) 17-25.
- rsst/papers/rsst-jctb-1997.pdf: JCTB 70 (1997) 2-44; the
  program checks its statement (3.2).
- rsst/papers/rsst-reducibility-arxiv.pdf: arXiv:1401.6481.
- rsst/papers/thomas-notices-1998.pdf: Notices AMS 45 (1998)
  848-859.
- The discharging program (arXiv:1401.6485) runs in 1.5 s
  total against 54 s for reduce.c, so it is not of interest.

# Facts about reduce.c

- 633 configurations, ring size at most 14 (137 have ring
  size 14), 249 D-reducible and 384 C-reducible.
- Needs `-std=gnu89` (K&R C) to compile with gcc 14.
- `power[i]` is 3^(i-1), so `live` has at most
  (3^13+1)/2 = 797162 entries, using 4 bits each; `real` is
  a bit array of at most 1485003 bits.
- Signed values occur (twisted colouring codes in
  `stillreal`, negative `matchweight` entries), but all
  magnitudes are below 2^23 (the largest are `matchweight`
  entries 2(3^13+3^12) = 4251528), so 32 bits suffice.
- Nearly all time goes to `testmatch`/`augment`/
  `checkreality`/`stillreal`.

# The ports

- port/src/ has the hand-written code (no data):
  common.c (input checks, edge numbering, tri-colourings,
  contract check), straight.c (the straight port of the
  rest) and fast.c (experiment, see below).
  tools/mkport.py writes the static array with the
  configurations as initializer followed by code files:
  port/reduce.c = common + straight (1000000 words),
  port/reducefast.c = common + fast (64400000 words).
- The initializer holds what ReadConf reads, without names
  and coordinates: per configuration `n r a b`, `k` and the
  2k contract vertices, then per vertex `i d` and the d
  neighbours; a 0 terminates the list.
- All checks of the original are kept (conditions (1)-(7) of
  ReadConf, contract checks, the claimed counts, the `real`
  overflow), and the number of configurations must be 633.
- `main` returns 0 iff everything checks, otherwise the exit
  code of the original for that error (1 for a wrong number
  of configurations).
- `x < 0` is written as `x > 2147483647`, `-x` as `0 - x`.
  No `u` suffixes on literals: `0u` would stay 32 bits in the
  64-bit variant.
- Layout of the static array `a` (as numbers in the code):

      0       configuration data (initializer, < 100000)
      100000  graph[i][j]        100000 + 16*i + j
      100500  power[i]           (3^(i-1))
      100520  simatchnumber[r]
      100540  data pointer; 100541 bit, 100542 realterm,
              100543 nchar, 100544 ring
      101000  matchweight[p][q][k]  101000 + 64*p + 4*q + k
      102100  weight[d]  (index of a matchweight row)
      102200  interval of augment depth d  102200 + 16*d + k
      102400  choice[i]
      102500  sum[64], 102600 twisted[64], 102700 untwisted[64]
      103000  angle[i][k]        103000 + 8*i + k
      103600  diffangle, 104200 sameangle (same shape)
      104800  edgeno[u][v]       104800 + 32*u + v
      105700  contract[0..62]
      105800  c[], 105900 forbidden[]
      106000  done[], 106050 max[], 106100 neighbour[]
      106150  weight[1..4] of record/inlive
      110000  real (bit array, words)
      200000  live (797162 entries), end 997162 < 1000000

- `make` builds everything in build/, `make check` compares
  traced versions of the ports with a traced original and
  runs mutation tests (tools/check.sh), `make time` times the
  original and both ports (user time, minimum of 3 runs, one
  after another: the machine is shared, which affects
  wall-clock time but hardly user time).
- A static array with an initializer is put in .data whole,
  so the executable is as large as the array (258 MB for
  reducefast).  Do not keep such binaries around: `make
  fast` compiles, runs and removes it.

# Results

Minimum user time of 3 runs (aarch64, gcc 14.2, -O2):

    original        54.14 s   2.2 MB
    straight 32-bit 57.31 s   4.6 MB
    straight 64-bit 57.42 s   8.3 MB
    fast 32-bit     55.3 s    141 MB (one run)

- The straight ports agree with the original on all 10265
  trace lines (extendable colourings, size of `live` after
  each round) and on 12 mutated inputs.
- fast.c replaces the rounds of testmatch/updatelive by one
  enumeration of all signed matchings (storing their codes
  with the mark type, plus a reverse index colouring ->
  matchings) and a worklist: per colouring and mark type a
  count of surviving matchings; when a colouring dies, its
  matchings die and the counts of their other colourings
  are decremented.  This computes the same greatest fixed
  point.  It returns 0 (so for every configuration the final
  size of `live` equals the claimed size of C' and the
  contract checks out) but is hardly faster.
- gprof of the original: stillreal 41%, checkreality 41%,
  augment 9%, updatelive 6%; stillreal is called 1.38e9
  times (all rounds together, about 4.5 full passes over
  the matchings).  gprof of fast.c: one pass (gather,
  collect, augment) takes 10.7 s, but propagate takes 36 s
  and `marked` 4.9 s (1.9e9 calls): about 1.9e9 (matching,
  colouring) pairs are stored, and most matchings die, so
  each pair is touched several times with random access
  into 100+ MB, against byte-sized `live` (0.8 MB, in cache)
  and early exit on the first dead colouring in the
  original.

# Workflow

- Commit before and after each interaction with the user.
