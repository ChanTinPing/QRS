#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 ]]; then
  echo "usage: $0 tail-fixture.txt" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
inputs=()
for input in "$@"; do
  inputs+=("$(realpath "$input")")
done
cd "$here/../../../../lean/lean-4.34.1"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
lake build Response.SATSign.FaceTailInteger
for source in Response/SATSign/GridCore Response/SATSign/FaceTailInteger "$here/FaceTailReplay"; do
  name="$(basename "$source")"
  lake env lean -c "$build/$name.c" "$source.lean"
  lake env leanc -O3 -c "$build/$name.c" -o "$build/$name.o"
done
lake env leanc -O3 -o "$build/replay" "$build/GridCore.o" "$build/FaceTailInteger.o" "$build/FaceTailReplay.o"
"$build/replay" "${inputs[@]}"
