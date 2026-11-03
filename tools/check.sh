#!/bin/bash
# Checks the ports against the original reduce.c:
# 1. traced versions of the original and of both ports must compute the
#    same number of extendable colourings and the same sequence of sizes
#    of `live' for every configuration;
# 2. on mutated inputs the ports must fail with the exit code of the
#    original (except for a missing configuration, which the original
#    accepts and the ports reject with exit code 1).

set -u
B=build/check
C=rsst/reduce/unavoidable.conf
CC="gcc -O2"
WARN="-std=c99 -pedantic -Wall -Wextra -Werror"
mkdir -p $B
fail=0

cat > $B/orig.sed <<'END'
s/printf("            %9ld", newnlive)/printf("NLIVE %ld\\n", newnlive)/
s/printf("\\n   There are %ld colour[^;]*;/printf("EXTENT %ld\\n", extent);/
END
cat > $B/port.sed <<'END'
/^ *n = updatelive(ncodes);/a\
printf("NLIVE %.0f\\n", (double) n);
/^ *nlive = findlive(ncodes);/a\
printf("EXTENT %.0f\\n", (double) ncodes - nlive);
END
sed -f $B/orig.sed rsst/reduce/reduce.c > $B/orig_trace.c
{
  echo 'int printf(const char *, ...);'
  sed -f $B/port.sed port/reduce.c
} > $B/port_trace.c
grep -c -E 'NLIVE|EXTENT' $B/orig_trace.c $B/port_trace.c
$CC -std=gnu89 -w -o $B/orig_trace $B/orig_trace.c || exit 1
$CC $WARN -o $B/trace32 $B/port_trace.c || exit 1
$CC $WARN -D'unsigned=unsigned long' -o $B/trace64 $B/port_trace.c || exit 1

$B/orig_trace $C | grep -E '^(NLIVE|EXTENT)' > $B/orig.trace
for p in trace32 trace64; do
  $B/$p | grep -E '^(NLIVE|EXTENT)' > $B/$p.trace
  r=${PIPESTATUS[0]}
  if [ $r -ne 0 ]; then
    echo "FAIL: $p exits with $r"
    fail=1
  fi
  if cmp -s $B/orig.trace $B/$p.trace; then
    echo "ok: $p trace equals original ($(wc -l < $B/orig.trace) lines)"
  else
    echo "FAIL: $p trace differs from original"
    fail=1
  fi
done

mutant() {
  expect=$1
  shift
  rm -f $B/m.conf $B/m.c $B/m32 $B/m64
  python3 -I tools/mutate.py $C $B/m.conf "$@" || exit 1
  python3 -I tools/mkport.py $B/m.conf 1000000 $B/m.c \
    port/src/common.c port/src/straight.c || exit 1
  $CC $WARN -o $B/m32 $B/m.c || exit 1
  $CC $WARN -D'unsigned=unsigned long' -o $B/m64 $B/m.c || exit 1
  build/orig $B/m.conf > /dev/null
  ro=$?
  $B/m32
  r32=$?
  $B/m64
  r64=$?
  if [ "$*" = drop ]; then
    want="0 1 1"
  else
    want="$expect $expect $expect"
  fi
  if [ "$ro $r32 $r64" = "$want" ]; then
    echo "ok: mutation '$*': original/32/64 exit with $ro/$r32/$r64"
  else
    echo "FAIL: mutation '$*': original/32/64 exit with $ro/$r32/$r64"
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

rm -f $B/orig_trace $B/trace32 $B/trace64 $B/m32 $B/m64
if [ $fail -eq 0 ]; then
  echo "all checks passed"
fi
exit $fail
