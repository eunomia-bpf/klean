#!/usr/bin/env bash
# Compile a C implementation and attack it with a compiled harness.
# usage: c/falsify.sh <impl.c> <harness.c> <workdir>
set -euo pipefail
impl=$1; harness=$2; work=$3
mkdir -p "$work"
obj="$work/impl.o"
bin="$work/harness"
gcc -O0 -g -Dmain=klean_impl_main -c "$impl" -o "$obj"
gcc -O0 -g "$harness" "$obj" -o "$bin"
if "$bin"; then
  echo "FALSIFY ok: $impl"
  exit 0
else
  code=$?
  echo "FALSIFY failed: $impl (exit $code); reproducer: $bin"
  echo "--- reproducer source ---"
  cat "$harness"
  exit 1
fi
