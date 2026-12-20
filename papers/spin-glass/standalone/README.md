# LaTeX source and build

[Read the paper](../spin-glass.pdf) · [LaTeX source](spin-glass.tex) · [Lean verification](../attachments/VERIFICATION.md)

Use a full TeX Live installation with pdfLaTeX, Latin Modern, AMS fonts and TikZ. The manuscript uses the [shared paper style](../../cube/standalone/qrs-paper.sty). Both figures are drawn directly in TikZ.

From this directory, run

```sh
sh build.sh spin-glass build
```

The script runs pdfLaTeX three times with shell escape disabled and checks the final log. It writes `build/spin-glass.pdf`. The published copy sits beside the [article entry](../README.md).
