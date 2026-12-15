# LaTeX source and build

- [Paper: The exact threshold for random 3-SAT](../sat3.pdf)
- [Analytical proof supplement](../proof-supplement.pdf) (input selection, planted construction, entropy and the return to the original formula)
- [Continuous sign and certificate supplement](../certificate-supplement.pdf) (the stationary-channel inequalities and numerical inputs)

To rebuild with pdfLaTeX and a standard TeX Live installation providing AMS fonts, Latin Modern, the RSFS script font, and `xurl`, run in this directory:

```sh
sh build.sh build-paper
sh build-supplement.sh build-proof
sh build-certificates.sh build-sign
```

The three PDFs are generated as `build-paper/sat3.pdf`, `build-proof/proof-supplement.pdf` and `build-sign/certificate-supplement.pdf`. To follow links between them and to the proof artifacts, place copies beside the [article entry](../README.md). The [source index](../attachments/SOURCE-INDEX.md) maps claims to exact proof derivations; the [arithmetic replay](../attachments/CHECKS.md) lists the checks and data. For the Lean endpoint and replay status see the [verification guide](../../../VERIFICATION.md#random-3-sat).
