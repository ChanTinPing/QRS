# LaTeX source and build

- [Read the paper](../zigzag.pdf)
- [Read the proof supplement](../proof-supplement.pdf): The eleven comparison chapters and two auxiliary arguments.

The paper determines the full-sequence fluctuation exponent for $G(n,1/2)$.

Use pdfLaTeX with a standard TeX Live installation providing AMS fonts, Latin Modern, RSFS and `xurl`. In this directory run:

```sh
sh build.sh zigzag build-paper
sh build.sh proof-supplement build-proof
```

Place copies of the PDFs beside the [article entry](../README.md) to follow repository-relative links. The [verification record](../../../VERIFICATION.md) distinguishes research endpoints and release replays.
