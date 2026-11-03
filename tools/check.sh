#!/bin/bash
# Checks the ports against the original reduce.c:
# 1. traced versions of the original and of the ports must compute, for
#    every configuration, the same number of extendable colourings, the
#    same sequence of sizes of `live' after each round, and the same
#    final `live' (by a hash); for the variants that do not iterate in
#    rounds like the original (sweep, fast) only the final size of
#    `live' and its hash are compared;
# 2. on mutated inputs the ports must fail with the exit code of the
#    original (except for a missing configuration, which the original
#    accepts and the ports reject with exit code 1).
# Variants whose name starts with m are machine code, compiled from the
# C variant without the m by tools/cc.py (64 bit, AArch64).
# The variants to check can be given as arguments (default: all).

set -u
B=build/check
C=rsst/reduce/unavoidable.conf
CC="gcc -O2"
WARN="-std=c99 -pedantic -Wall -Wextra -Werror"
VARIANTS=${*:-straight32 straight64 straightpacked64 list32 sweep32 \
  sweep64 sweeppacked64 mstraight mstraightpacked msweep msweeppacked}
mkdir -p $B
fail=0
HLIVE='s/a\[200000 + q\] != 0/'
HNIBBLE='((a[200000 + (q >> 4)] >> ((q \& 15) << 2)) \& 15) != 0/'
HSLOT='((a[200000 + (q >> 1)] >> ((q \& 1) << 5)) \& 4294967295) != 0/'

# generate CONF NAME OUT: write the port NAME for configurations CONF
generate() {
  case $2 in
    m*) generate $1 ${2#m} $3 ;;
    straightpacked*) python3 -I tools/mkport.py $1 1000000 $3 \
                       port/src/livepacked.c port/src/common.c \
                       port/src/straightpacked.c ;;
    straight*) python3 -I tools/mkport.py $1 1000000 $3 \
                 port/src/live.c port/src/common.c port/src/straight.c ;;
    list*) python3 -I tools/mkport.py $1 10000000 $3 \
             port/src/live.c port/src/common.c port/src/list.c ;;
    sweeppacked*) python3 -I tools/mkport.py $1 10000000 $3 \
                    port/src/live32.c port/src/common.c \
                    port/src/sweeppacked.c ;;
    sweep*) python3 -I tools/mkport.py $1 10000000 $3 \
              port/src/live.c port/src/common.c port/src/sweep.c ;;
    fast*) python3 -I tools/mkport.py $1 64400000 $3 \
             port/src/live.c port/src/common.c port/src/fast.c ;;
  esac
}

# compile NAME SRC OUT
compile() {
  case $1 in
    m*) python3 -I tools/cc.py $2 $3.s && as -o $3.o $3.s &&
          as -o $B/wrapper.o machine/aarch64/wrapper.s &&
          ld -static -T machine/aarch64/link.ld -o $3 $B/wrapper.o $3.o &&
          rm -f $3.o $B/wrapper.o ;;
    *64) $CC $WARN '-Dunsigned=unsigned long' -o $3 $2 ;;
    *) $CC $WARN -o $3 $2 ;;
  esac
}

cat > $B/orig.sed <<'END'
s/printf("            %9ld", newnlive)/printf("NLIVE %ld\\n", newnlive)/
s/printf("\\n   There are %ld colour[^;]*;/printf("EXTENT %ld\\n", extent);/
/^ *checkcontract(live, nlive, diffangle, sameangle, contract, power);/i\
{ long q, h = 0;\
for (q = 0; q < ncodes; q++) {\
if (live[q]) h = (h * 31 + q) & 16777215;\
}\
printf("HASH %ld\\n", h); }
END
cat > $B/port.sed <<'END'
/^ *n = updatelive(ncodes);/a\
printf("NLIVE %.0f\\n", (double) n);
/^ *nlive = findlive(ncodes);/a\
printf("EXTENT %.0f\\n", (double) ncodes - nlive);
/^ *nlive = \(countlive\|propagate\)(ncodes);/a\
printf("NLIVE %.0f\\n", (double) nlive);
/^ *e = checkcontract(nlive);/i\
{ unsigned q, h = 0;\
for (q = 0; q < ncodes; q++) {\
if (a[200000 + q] != 0) h = (h * 31 + q) & 16777215;\
}\
printf("HASH %.0f\\n", (double) h); }
END
cat > $B/m.sed <<'END'
/^ *n = updatelive(ncodes);/a\
__trace(2, n);
/^ *nlive = findlive(ncodes);/a\
__trace(1, ncodes - nlive);
/^ *nlive = \(countlive\|propagate\)(ncodes);/a\
__trace(2, nlive);
/^ *e = checkcontract(nlive);/i\
{ unsigned q, h; h = 0;\
for (q = 0; q < ncodes; q++) {\
if (a[200000 + q] != 0) h = (h * 31 + q) & 16777215;\
}\
__trace(3, h); }
END
sed -f $B/orig.sed rsst/reduce/reduce.c > $B/orig_trace.c
$CC -std=gnu89 -w -o $B/orig_trace $B/orig_trace.c || exit 1
$B/orig_trace $C | grep -E '^(NLIVE|EXTENT|HASH)' > $B/orig.trace
rm -f $B/orig_trace
awk '/^NLIVE/ { last = $0; next } /^HASH/ { print last } { print }' \
  $B/orig.trace > $B/orig.final

for v in $VARIANTS; do
  generate $C $v $B/$v.c || exit 1
  case $v in
    m*) sed -f $B/m.sed $B/$v.c > $B/${v}_trace.c ;;
    *) {
         echo 'int printf(const char *, ...);'
         sed -f $B/port.sed $B/$v.c
       } > $B/${v}_trace.c ;;
  esac
  # the hash reads `live' in the layout of the variant
  case $v in
    *straightpacked*) sed -i "$HLIVE$HNIBBLE" $B/${v}_trace.c ;;
    *sweeppacked*) sed -i "$HLIVE$HSLOT" $B/${v}_trace.c ;;
  esac
  compile $v $B/${v}_trace.c $B/$v || exit 1
  $B/$v | grep -E '^(NLIVE|EXTENT|HASH)' > $B/$v.trace
  r=${PIPESTATUS[0]}
  rm -f $B/$v $B/$v.s
  if [ $r -ne 0 ]; then
    echo "FAIL: $v exits with $r"
    fail=1
  fi
  case $v in
    sweep*|fast*|msweep*|mfast*) ref=$B/orig.final ;;
    *) ref=$B/orig.trace ;;
  esac
  if cmp -s $ref $B/$v.trace; then
    echo "ok: $v trace equals original ($(wc -l < $ref) lines)"
  else
    echo "FAIL: $v trace differs from original"
    fail=1
  fi
done

mutant() {
  expect=$1
  shift
  rm -f $B/m.conf
  python3 -I tools/mutate.py $C $B/m.conf "$@" || exit 1
  build/orig $B/m.conf > /dev/null
  got=$?
  want=$expect
  for v in $VARIANTS; do
    generate $B/m.conf $v $B/m.c || exit 1
    compile $v $B/m.c $B/m || exit 1
    $B/m
    got="$got/$?"
    rm -f $B/m $B/m.s
    if [ "$*" = drop ]; then
      want="$want/1"
    else
      want="$want/$expect"
    fi
  done
  if [ "$*" = drop ]; then
    want="0${want#$expect}"
  fi
  if [ "$got" = "$want" ]; then
    echo "ok: mutation '$*': exit codes $got"
  else
    echo "FAIL: mutation '$*': exit codes $got, expected $want"
    fail=1
  fi
}

mutant 31 1 1 '10   6      17       0'
mutant 25 4 1 '12   8      81     155'
mutant 24 4 2 ' 0'
mutant 23 1 2 ' 1  7  8'
mutant 21 4 2 ' 4  1  2  3  9  5 11  7 11'
mutant 29 4 2 ' 4  1  3  3  9  5 11  7 11'
mutant 26 4 2 ' 4  1 12  3  9  5 11  7 11'
mutant 22 4 2 ' 4  1  9  1 12  5 11  7 11'
mutant 13 4 2 ' 5  1  9  3  9  5 11  7 11  2  9'
mutant 57 2 10 ' 8  6  3  2  9 10 11  1'
mutant 14 2 3 ' 2  4  2  8 11  7'
mutant 1 drop

if [ $fail -eq 0 ]; then
  echo "all checks passed (original/$(echo $VARIANTS | tr ' ' /))"
fi
exit $fail
