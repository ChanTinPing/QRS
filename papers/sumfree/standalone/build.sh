#!/bin/sh
set -eu
cd "$(dirname "$0")"
style_dir="$(cd ../../cube/standalone && pwd)"
export TEXINPUTS="$style_dir:${TEXINPUTS:-}:"
out="${1:-build}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
engine="${PDFLATEX:-pdflatex}"
for pass in 1 2 3; do
  if ! "$engine" -no-shell-escape -halt-on-error -file-line-error \
       -interaction=nonstopmode -output-directory="$out" bennett.tex \
       > "$out/pass-$pass.log" 2>&1; then
    tail -n 60 "$out/pass-$pass.log" >&2
    exit 1
  fi
done
if grep -E 'Warning|Overfull|multiply defined|Emergency stop|Undefined control sequence|Missing character' "$out/pass-3.log"; then
  printf '%s\n' 'Check the final LaTeX log before using the PDF.' >&2
  exit 1
fi
printf '%s\n' "$out/bennett.pdf"
