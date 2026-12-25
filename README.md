# Query–Response Systems · Lean formalizations

The nine Comparator configurations select 51 theorems from the Lean proofs.
The QRS configuration selects 16 results on moments, Gram comparisons and
tree compression. The library retains the seven foundational proofs.
The [statement index](docs/palomar/README.md) links each
paper to its Comparator configuration, hypotheses and proof modules.
The [manuscripts and supplements](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/README.md)
are maintained separately. [中文](README.zh-CN.md)

## Reproduce a result

Use Lean 4.37.1 with the committed Lake manifest. From the repository root,
run the following for the QRS theory.

```sh
lake exe cache get
lake build +Challenge +Solution
lake comparator --config comparator.json --json
```

For an application, use the configuration and modules in its row of the
[statement index](docs/palomar/README.md). The root remains the Lake project.

## Authors and AI contributions


The manuscripts in the linked research collection on long-range spin glasses, Erdős–Rényi
colouring, regular graph colouring, triangle removal, sum-free sets and the
hypercube list **CHAN TIN PING** as sole author. Their first pages describe
Chan's contributions to the research programme and credit ChatGPT and Codex
for mathematical arguments, Lean formalization and writing.

The QRS theory, random 3-SAT and Zigzag manuscripts in that collection have
the byline **ChatGPT and CHAN TIN PING**. The [Hexagon version of Zigzag](https://hexagonmath.org/2612.04864v1)
has a separate contributor record. Each paper's attribution refers to its
specific version.

## Licence

Apache-2.0 covers this complete formalization snapshot. See the
[scope and retained notices](LICENSE-SCOPE.md) and [licence text](LICENSE).
