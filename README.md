# Query–Response Systems · Lean formalizations

**CHAN TIN PING**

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

## Authorship and AI contributions

**CHAN TIN PING** is the sole author and responsible maintainer of the nine
QRS projects. He initiated and directed the research, developed its conceptual
framework and formulated the queries. ChatGPT and Codex contributed to the
mathematical arguments, Lean proofs, computational checks and writing.

The [hypercube paper on Hexagon](https://hexagonmath.org/2612.05240v1) lists
**CHAN TIN PING** as its sole author and describes the AI contributions
separately. Some earlier manuscripts use a different byline. When citing a
specific version, use the author information printed in that version.

## Licence

Apache-2.0 covers this complete formalization snapshot. See the
[scope and retained notices](LICENSE-SCOPE.md) and [licence text](LICENSE).
