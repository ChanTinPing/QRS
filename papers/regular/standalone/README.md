# LaTeX source and build

[Complete paper](../regular.pdf) · [Main source](regular.tex) · [Proof supplement only](../proof-supplement.pdf) · [Lean verification](../attachments/VERIFICATION.md)

The [abstract](abstract.tex), [main text](manuscript-body.tex) and [proof chapters](proof-source/) form the 31-page paper. The [separate supplement](proof-supplement.tex) uses the same proof chapters. Both editions use the [shared style](../../cube/standalone/qrs-paper.sty).

Use pdfLaTeX with Latin Modern, AMS fonts, RSFS, TikZ and xurl. From this directory run

~~~sh
sh build.sh regular build-paper
sh build.sh proof-supplement build-proof
~~~

The script runs three passes with shell escape disabled and checks the final log. It writes `build-paper/regular.pdf` and `build-proof/proof-supplement.pdf`. Keep both PDFs together for links from the separate supplement back to the paper. The complete paper can be read on its own.
