#!/usr/bin/env bash
# Exercise the checked-in contracts and isolate mutations from the source tree.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
export KLEAN_ROOT=${KLEAN_ROOT:-$(cd "$here/../.." && pwd)}
cli="$KLEAN_ROOT/.lake/build/bin/klean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir proofs
ln -s "$here"/{.klean.toml,ring.c,ring.h} .
ln -s "$here/proofs/Specs.lean" proofs/
store=proofs/ast-hashes.json
cp "$here/$store" "$store"

verify() {
    "$cli" verify --config .klean.toml "$@"
}

expect_failure() {
    local message=$1
    shift
    if verify "$@" > result.log 2>&1 || ! grep -Fq "$message" result.log; then
        cat result.log >&2
        echo "Expected verification failure containing $message" >&2
        exit 1
    fi
    echo "Rejected as expected ($message)"
}

"${CC:-cc}" -std=c11 -Wall -Wextra -Werror ring.c -o test-ring
./test-ring
verify
test ! -e VerifyBundle
test ! -e KleanBundle
grep -Fxq 'Declared theorems: 9' klean-summary.md
grep -Fxq 'Axioms used by the proof bundle: propext, Classical.choice, Quot.sound' klean-summary.md

# The local Specs module and the ISA library's Specs.* imports must coexist.
# The audit must also see private declarations in a Lean module.
printf 'import Klean.Isa\n' > proofs/Helper.lean
cat > proofs/Local.lean <<'EOF'
module
private theorem zeroCount (n : Nat) : n - n = 0 := Nat.sub_self n
EOF
verify
grep -Fxq 'Declared theorems: 10' klean-summary.md
rm proofs/Helper.lean proofs/Local.lean

# Changing only the operator must invalidate the stored AST before proof checking.
unlink ring.h
sed 's/head - tail/head + tail/' "$here/ring.h" > ring.h
expect_failure "stale/mismatched AST for ring_count"
expect_failure "proof build failed" --update-store
cmp "$store" "$here/$store"
ln -sf "$here/ring.h" ring.h

# A declaration with the same suffix cannot stand in for the extracted main.
unlink proofs/Specs.lean
sed '/^theorem main_entry/c def Shadow.fn_main : Nat := 0\ntheorem main_entry : Shadow.fn_main = 0 := rfl' \
    "$here/proofs/Specs.lean" > proofs/Specs.lean
expect_failure "COVERAGE FAIL"
ln -sf "$here/proofs/Specs.lean" proofs/Specs.lean

# Alter the stored digest independently of the C source.
sed 's/"hash": "[0-9]*"/"hash": "0"/g' "$here/$store" > "$store"
expect_failure "stale/mismatched AST for ring_count"

# The audit also covers unused definitions. A failed update must leave even
# a stale store untouched.
cat > proofs/Helper.lean <<'EOF'
import Klean.AxiomSelftest
def unusedWitness : { n : Nat // n = 2 } := ⟨2, Klean.AxiomSelftest.bad_custom⟩
EOF
cp "$store" before.json
expect_failure "axiom-dep Klean.AxiomSelftest.badAx in unusedWitness" --update-store
cmp "$store" before.json
