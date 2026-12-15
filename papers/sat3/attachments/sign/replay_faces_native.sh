#!/usr/bin/env bash
set -euo pipefail
if [[ $# -eq 0 ]]; then
  echo "usage: $0 face_low.raw [face_mixed.raw]" >&2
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
lake build Response.SATSign.FaceIntegerKernel
for source in Response/SATSign/GridCore Response/SATSign/FaceIntegerKernel "$here/FaceReplay"; do
  name="$(basename "$source")"
  lake env lean -c "$build/$name.c" "$source.lean"
  lake env leanc -O3 -c "$build/$name.c" -o "$build/$name.o"
done
lake env leanc -O3 -o "$build/replay" "$build/GridCore.o" "$build/FaceIntegerKernel.o" "$build/FaceReplay.o"
"$build/replay" "${inputs[@]}"
