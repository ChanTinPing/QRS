#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$(uname -s)" in
  MINGW*|MSYS*) sep=';' ;;
  *) sep=':' ;;
esac
export TEXINPUTS="../../cube/standalone${sep}${TEXINPUTS:-}${sep}"
source="${1:?specify a LaTeX entry name without the .tex suffix}"
out="${2:-build}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
engine="${PDFLATEX:-pdflatex}"
for pass in 1 2 3; do
  if ! "$engine" -no-shell-escape -halt-on-error -file-line-error \
       -interaction=nonstopmode -output-directory="$out" "$source.tex" \
       > "$out/pass-$pass.log" 2>&1; then
    tail -n 60 "$out/pass-$pass.log" >&2
    exit 1
  fi
done
if grep -E 'Warning|Overfull|multiply defined|Emergency stop|Undefined control sequence' "$out/pass-3.log"; then
  printf '%s\n' 'Check the final LaTeX log before using the PDF.' >&2
  exit 1
fi
printf '%s\n' "$out/$source.pdf"
