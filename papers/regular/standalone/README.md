# LaTeX source and build

- [Read the paper](../regular.pdf)
- [Read the proof supplement](../proof-supplement.pdf): The marked-pairing, overlap, and extension estimates.

It gives the limiting integer for sufficiently large fixed degree and every admissible vertex order; earlier results supply the off-boundary and negative-sign bounds.

Use pdfLaTeX with a standard TeX Live installation providing AMS fonts, Latin Modern, RSFS and `xurl`. In this directory run:

```sh
sh build.sh regular build-paper
sh build.sh proof-supplement build-proof
```

Place copies of the PDFs beside the [article entry](../README.md) to follow repository-relative links. The [verification record](../../../VERIFICATION.md) distinguishes research endpoints and release replays.
