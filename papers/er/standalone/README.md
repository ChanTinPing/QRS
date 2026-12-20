# LaTeX source and build

[Complete paper](../erdos-renyi.pdf) · [Main source](erdos-renyi.tex) · [Proof supplement only](../proof-supplement.pdf) · [Lean verification](../attachments/VERIFICATION.md)

The [abstract](abstract.tex), [main text](manuscript-body.tex) and [proof chapters](proof-source/) form the 53-page paper. The [separate supplement](proof-supplement.tex) uses the same proof chapters. Both editions use the [shared style](../../cube/standalone/qrs-paper.sty).

Use pdfLaTeX with Latin Modern, AMS fonts, RSFS, TikZ and xurl. From this directory run

~~~sh
sh build.sh erdos-renyi build-paper
sh build.sh proof-supplement build-proof
~~~

The script runs three passes with shell escape disabled and checks the final log. It writes `build-paper/erdos-renyi.pdf` and `build-proof/proof-supplement.pdf`. Keep both PDFs together for links from the separate supplement back to the paper. The complete paper can be read on its own.
