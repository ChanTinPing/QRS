# What survives random triangle removal?

[Read the PDF](../triangle-removal.pdf) · [Proof and formalization notes](../README.md)

The complete text and appendices are in [triangle-removal.tex](triangle-removal.tex). All three papers use the [shared style](../../cube/standalone/qrs-paper.sty). The links to the Lean sources specify the revision used for the comparison.

Use a full TeX Live installation with pdfLaTeX, Latin Modern, AMS packages, TikZ, booktabs, xurl and mathrsfs. Run the following command from the repository root.

```sh
sh papers/triangle-removal/standalone/build.sh triangle-removal build-paper
```

The script compiles three times, checks the final log and writes `papers/triangle-removal/standalone/build-paper/triangle-removal.pdf`.

The earlier manuscript body and proof-source files are retained for reference. The earlier [supplement](../proof-supplement.pdf) has its own build command, `sh papers/triangle-removal/standalone/build.sh proof-supplement build-proof`.
