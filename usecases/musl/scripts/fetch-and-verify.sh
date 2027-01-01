#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1
scripts=$(dirname "$0")
root=${1:?usage: fetch-and-verify.sh DIRECTORY [--lock FILE]}
shift
python3 "$scripts/build.py" "$root"
exec python3 "$scripts/sweep.py" --build-dir "$root/build" --work-dir "$root/run" "$@"
