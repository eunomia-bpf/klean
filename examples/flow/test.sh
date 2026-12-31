#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export KLEAN_ROOT=${KLEAN_ROOT:-$(cd "$here/../.." && pwd)}
unset KLEAN_LLVM_BUILD_DIR
cli="$KLEAN_ROOT/.lake/build/bin/klean"
python3 "$here/targets.py"
python3 "$here/packs.py"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
ln -s "$here"/{.klean.toml,compile_commands.json,critical.c} .
printf 'keep\n' > critical.d
printf 'keep\n' > critical.o

reject() {
    local message=$1
    shift
    if "$cli" verify "$@" > result.log 2>&1 || ! grep -Fq "$message" result.log; then
        cat result.log >&2
        echo "Expected failure containing $message" >&2
        exit 1
    fi
}

"$cli" verify --config .klean.toml
grep -Fq '2 kernel-checked Flow certificates, 0 findings' klean-summary.md
grep -Fq 'emptyMemoryClobber' .klean/work/verify/asm.jsonl
test "$(cat critical.d)" = keep
test "$(cat critical.o)" = keep
{ echo '[other]'; cat .klean.toml; } > table.toml
reject 'table.toml:1:0: unknown key other' --config table.toml
cat > nul.toml <<'EOF'
backend = "llvm"
compile_commands = "compile_commands.json\u0000other"
EOF
reject 'key compile_commands: unexpected NUL' --config nul.toml
reject 'cannot use Csyntax' --update-store
sed 's/critical.c/missing.c/' .klean.toml > missing.toml
reject 'missing compile commands' --config missing.toml

# Exercise discovery in a separate build directory, including a graph large
# enough for Lean's printer to break the edge list across lines.
mkdir build
printf 'compile_commands = "compile_commands.json"\ntargets = []\n' > discover.toml
cat > build/compile_commands.json <<'EOF'
[
  {"directory": ".", "file": "skip.S", "command": "false"},
  {"directory": ".", "file": "many.c", "arguments": ["clang", "-O0", "-c", "many.c"]}
]
EOF
{
    echo 'extern void spin_lock(void *), spin_unlock(void *), step(int);'
    echo 'void many(void *p, int x) { spin_lock(p);'
    for i in {1..12}; do echo "if (x == $i) step($i);"; done
    echo 'spin_unlock(p); }'
} > build/many.c
KLEAN_LLVM_BUILD_DIR="$work/build" "$cli" verify --config discover.toml
grep -Fq '"many"' .klean/work/verify/flow.jsonl
test ! -e build/many.ll

# Reuse the same workspace. A stale extract would miss both edits.
unlink critical.c
sed '/^    spin_unlock(lock);/a\    spin_unlock(lock);' "$here/critical.c" > critical.c
reject 'release-unheld'
"$cli" verify --flow-report
grep -Fq 'release-unheld' .klean/work/verify/flow.jsonl
sed '/^    rcu_read_unlock();/i\    schedule();' "$here/critical.c" > critical.c
reject 'sleep-in-atomic'
printf 'invalid C\n' > critical.c
reject 'LLVM extraction failed' --flow-report
grep -Fq 'Verification incomplete' klean-summary.md

# Replay an explicit IR target without a compilation database.
clang -O1 -S -emit-llvm "$here/critical.c" -o 'fresh #1,rev=2.ll'
cat > ir.toml <<'EOF'
backend = 'llvm'
targets = [
    "fresh \u00231,rev=2.ll", # one path
]
EOF
"$cli" verify --config "$work/ir.toml"
grep -Fq 'fresh #1,rev=2.ll' .klean/work/verify/flow.jsonl
echo 'invalid IR' >> 'fresh #1,rev=2.ll'
reject 'LLVM extraction failed' --config ir.toml

# Replaying a later shard can fail after an earlier one passed. Provisional
# verdicts must stay out of the published reports.
reports=.klean/work/verify
no_reports() {
    test ! -e "$reports/flow.jsonl"
    test ! -e "$reports/asm.jsonl"
    test -z "$(find "$reports" -name '*.tmp' -print -quit)"
}
no_reports
cat > critical.c <<'C'
extern void spin_lock(void *), spin_unlock(void *);
C
for i in {1..65}; do
    echo "void check$i(void *p) { spin_lock(p); spin_unlock(p); }" >> critical.c
done
mkdir bin
REAL_LAKE=$(command -v lake)
export REAL_LAKE
cat > bin/lake <<'SH'
#!/bin/sh
if test -e "$PROJECT_DIR/first-shard"; then
    echo 'second replay interrupted' >&2
    exit 1
fi
touch "$PROJECT_DIR/first-shard"
exec "$REAL_LAKE" "$@"
SH
chmod +x bin/lake
PROJECT_DIR=$work PATH="$work/bin:$PATH" reject 'second replay interrupted'
no_reports
grep -Fq 'Verification incomplete' klean-summary.md

# A completed analysis with only findings is still a failure in report mode.
echo 'extern void spin_unlock(void *); void drop(void *p) { spin_unlock(p); }' > critical.c
reject 'no verified Flow certificates' --flow-report
grep -Fq '0 kernel-checked Flow certificates, 1 findings' klean-summary.md
grep -Fq 'release-unheld' "$reports/flow.jsonl"
test -f "$reports/asm.jsonl"
test ! -s "$reports/asm.jsonl"

# Invalidate reports even before backend selection or successful extraction.
reject 'missing config' --config absent.toml
no_reports
test ! -e klean-summary.md
