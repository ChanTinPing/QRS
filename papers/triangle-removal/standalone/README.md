# LaTeX source and build

- [Read the paper](../triangle-removal.pdf)
- [Read the proof supplement](../proof-supplement.pdf): the centered four-cycle comparison, critical sampling and the maximum-codegree proof.

Use pdfLaTeX with a standard TeX Live installation providing AMS fonts, Latin Modern, RSFS and `xurl`. In this directory run:

```sh
sh build.sh triangle-removal build-paper
sh build.sh proof-supplement build-proof
```

Place copies of the PDFs beside the [article entry](../README.md) to follow repository-relative links. The [Lean 4.19.0 project](../../../lean/lean-4.19.0/README.md) and the [continuation checks](../../../lean/lean-4.19.0/Continuation/README.md) identify the checked theorem statements and separate replay scopes.
