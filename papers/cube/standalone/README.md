# The final size of the square-free process on the hypercube

[Read the PDF](../cube.pdf) · [Proof and formalization notes](../README.md)

The complete text and appendices are in [cube.tex](cube.tex). All three papers use the [shared style](../../cube/standalone/qrs-paper.sty). The links to the Lean sources specify the revision used for the comparison.

Use a full TeX Live installation with pdfLaTeX, Latin Modern, AMS packages, TikZ and booktabs. Run the following command from the repository root.

```sh
sh papers/cube/standalone/build.sh
```

The script compiles three times, checks the final log and writes `papers/cube/standalone/build/cube.pdf`.
