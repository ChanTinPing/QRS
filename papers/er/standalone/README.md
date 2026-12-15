# LaTeX source and build

- [Read the paper](../erdos-renyi.pdf)
- [Read the proof supplement](../proof-supplement.pdf) (the six-chapter lower-bound argument and two supporting derivations)

From this directory, using a standard TeX Live installation with pdfLaTeX, AMS fonts, Latin Modern, RSFS and `xurl`:

```sh
sh build.sh erdos-renyi build-paper
sh build.sh proof-supplement build-proof
```

The PDFs are generated in the specified output directories. Copies placed beside the [article entry](../README.md) can follow the repository-relative proof links. The [verification record](../../../VERIFICATION.md) distinguishes the formalized research endpoint from a clean export replay.
