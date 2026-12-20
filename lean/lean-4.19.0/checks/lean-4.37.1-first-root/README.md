# JSP-960 maximum-codegree proof on Lean 4.37.1

The first published base root, `BookJointSurvivalUniformDeletionTheorem`, ran the strict 660-module replay for the uniform-deletion maximum-codegree theorem. A second invocation of the repository verifier revalidated the exact checkpoint and repeated the endpoint's axiom check. It was a checkpoint verification, not a second clean compilation.

- [Source and proof object inventory](SOURCES-AND-OBJECTS.tsv); [environment](ENVIRONMENT.json); [direct public imports](PUBLIC-IMPORTS.txt).
- [First replay axiom output](native-axioms.txt) and [checkpoint axiom output](checkpoint-axioms.txt) agree byte for byte. The theorem `uniformDeletion_max_common_neighbours` depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The four other base roots and the whole-graph continuation are outside this receipt.

From `lean/lean-4.19.0` with the pinned 4.37.1 dependencies:

```sh
lake env python3 replay.py --root BookJointSurvivalUniformDeletionTheorem
```

To resume a valid object directory previously created by this verifier, use `--checkpoint DIR --mathlib PATH`. The historical directory name is retained for links; `lean-toolchain` is the version pin.
