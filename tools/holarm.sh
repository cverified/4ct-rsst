#!/bin/bash
# HOL Light with the rule ARM_COMPUTE (hol/arm_rule.ml) loaded early,
# directly after parser.ml, as it would be in the kernel.  The installed
# HOL Light is not changed: build/hol/ gets copies of its hol.ml and
# hol_lib.ml, with the extra file inserted.  The toplevel runs in hol/
# and reads OCaml phrases from stdin, for example
#   echo 'loadt "test.ml";;' | tools/holarm.sh

set -eu
# the HOL Light directory of hol.sh (the one the repl scripts use)
D=$(sed -n 's/^export HOLLIGHT_DIR=//p' "$(command -v hol.sh)")
R=$(cd "$(dirname "$0")/.." && pwd)
B=$R/build/hol
mkdir -p "$B"
sed "s|^loads \"parser.ml\";;.*|&\nloadt \"$R/hol/arm_rule.ml\";;|" \
  "$D/hol_lib.ml" > "$B/hol_lib.ml"
grep -q arm_rule "$B/hol_lib.ml"
sed "s|^else loads \"hol_lib.ml\";;|else loadt \"$B/hol_lib.ml\";;|" \
  "$D/hol.ml" > "$B/hol.ml"
grep -q "$B/hol_lib.ml" "$B/hol.ml"
cd "$R/hol"
HOLLIGHT_DIR=$D HOLLIGHT_USE_MODULE=0 exec "$D/ocaml-hol" \
  -init "$B/hol.ml" -I "$D"
