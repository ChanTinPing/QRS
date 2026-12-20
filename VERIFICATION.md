# Verification guide

[Collection](README.md) · [All papers](papers/README.md) · [Lean projects](lean/README.md) · [Reproduction](#reproduction) · [Release checks](#release-acceptance)

## Coverage

The collection includes Lean checks for [selected QRS theorems](#theory) and the main results of all eight applications. [Random 3-SAT](#random-3-sat) and [long-range spin glasses](#long-range-spin-glasses) have recorded clean builds of the released sources. For the other applications, the table links to the research checks and instructions for rebuilding from this repository.

| Paper | What Lean checks | Reproduce |
|---|---|---|
| [QRS](papers/qrs/README.md) | [Finite response laws, moment bounds and Gram comparisons](papers/qrs/attachments/VERIFICATION.md#verification-index) | [Main project](#main-project-and-qrs) |
| [Random 3-SAT](papers/sat3/README.md) | [Satisfiability on both strict sides of the threshold](papers/sat3/attachments/VERIFICATION.md#original-model-endpoint) | [Clean build](#clean-release-build) |
| [Erdős–Rényi colouring](papers/er/README.md) | [Both strict sides for sufficiently large fixed colour counts](papers/er/attachments/VERIFICATION.md) | [ER replay](lean/lean-4.34.1/proofs/er/PORTABLE-REPLAY.md) |
| [Zigzag](papers/zigzag/README.md) | [Concentration and anti-concentration exponents along the full sequence](papers/zigzag/zigzag.pdf#page=5) | [Zigzag replay](lean/lean-4.34.1/proofs/zigzag/REPLAY.md) |
| [Regular graphs](papers/regular/README.md) | [The typical chromatic number for sufficiently large fixed degrees](papers/regular/attachments/VERIFICATION.md#full-original-model-research-theorem) | [Regular replay](lean/lean-4.34.1/proofs/regular/REPLAY.md) |
| [Triangle removal](papers/triangle-removal/README.md) | [Maximum codegree and critical samples](lean/lean-4.19.0/README.md), [whole-graph separation](lean/lean-4.19.0/Continuation/checks/README.md) | [Two builds](#triangle-removal) |
| [Sum-free process](papers/sumfree/README.md) | [Uniform legal choices](lean/lean-4.34.1/Response/SumFree/Core/Process.lean) and [the leading constant](lean/lean-4.34.1/Response/SumFree/Final/Bennett.lean) | [Greedy processes](#greedy-processes) |
| [Hypercube](papers/cube/README.md) | [The two-sided order bound for the original process](papers/cube/VERIFICATION.md) | [Commands](#endpoint-commands) |
| [Long-range spin glasses](papers/spin-glass/README.md) | [All five theorems, Lemma 1, both corollaries and both appendices](papers/spin-glass/attachments/VERIFICATION.md) | [Clean builds and kernel replay](#long-range-spin-glasses) |

## Theory

The [Lean 4.37.1 theory replay](lean/lean-4.34.1/proofs/qrs-4.37.1/README.md) compiled the 80-module theory closure from scratch and audited 1,019 theorem declarations.

The [QRS library](lean/lean-4.34.1/Response/QRS.lean) passed strict compilation and a fresh import of 80 modules under Lean 4.34.1 at the [recorded revision](papers/qrs/attachments/VERIFICATION.md#build-record). The [verification index](papers/qrs/attachments/VERIFICATION.md#verification-index) gives each theorem’s hypotheses, Lean name and scope. Each application has its own verification record.

## Random 3-SAT

### Original-model endpoint

[`strict_threshold_actual`](lean/lean-4.34.1/proofs/sat3/SATReverseThresholdActual.lean) proves that the probability of satisfiability tends to one below the threshold and zero above it. It covers signed clauses on three distinct variables sampled with or without replacement. The theorem leaves equality open.

### Clean release build

The [Lean 4.37.1 replay](lean/lean-4.34.1/proofs/sat3/checks/lean-4.37.1/README.md) verified 2,770 modules from a hash-validated checkpoint, independently replayed both original-model entrypoints in LeanChecker, and passed nine axiom checks. The three paper attachments also passed on the pinned toolchain.

The [Windows build](lean/lean-4.34.1/proofs/sat3/checks/windows-2026-12-15/README.md) compiled all 2,745 project modules from an empty object directory and passed nine axiom checks. Use the [Linux replay instructions](lean/lean-4.34.1/proofs/sat3/README.md) to rebuild the proof.

### Selected proof components

The [3-SAT verification appendix](papers/sat3/attachments/VERIFICATION.md#selected-proof-components) maps the proof to Lean declarations. The [numerical replay](papers/sat3/attachments/CHECKS.md) checks the arithmetic separately.

## Sparse colouring

The [ER proof](papers/er/attachments/VERIFICATION.md) identifies the threshold for each sufficiently large fixed number of colours. The [regular-graph proof](papers/regular/attachments/VERIFICATION.md) determines the typical chromatic number of a uniform simple regular graph for sufficiently large fixed degrees. Both use the [graph colouring replay tools](#graph-colouring-replays).

## Reproduction

Choose the build for the paper you want to check. The default Lake build covers the shared library. The [graph colouring](#graph-colouring-replays), [3-SAT](#clean-release-build), [triangle removal](#triangle-removal) and [spin-glass](#long-range-spin-glasses) results have separate replay commands.

### Toolchain policy

Both projects pin Lean **4.37.1** and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Keep their build directories separate. The historical receipts below identify the version used in those runs; they do not attest to builds on a different toolchain.

### Main project and QRS

With elan and Git installed, start at the repository root. [Lake](lean/lean-4.34.1/lakefile.toml) pins the Mathlib revision.

```sh
cd lean/lean-4.34.1
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](lean/lean-4.34.1/Audit.lean) prints selected statements and axiom dependencies. It checks every imported theorem in the `Response` namespace and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

### Graph colouring replays

From `lean/lean-4.34.1/`, use Python 3.10 or later to check source hashes and imports without Git or Lean. Keep both `Response/` and `proofs/` in place.

```sh
python3 proofs/verify.py er --plan-only
python3 proofs/verify.py regular --plan-only
python3 proofs/verify.py zigzag --plan-only
```

After preparing Mathlib, replace `--plan-only` with `-j 1` to compile and audit the [ER](lean/lean-4.34.1/proofs/er/ERThreshold.lean), [regular](lean/lean-4.34.1/proofs/regular/DotRegularActualFinal.lean) or [Zigzag](lean/lean-4.34.1/proofs/zigzag/ZigzagConjecture10.lean) theorem. Add `--rev HEAD` to read committed sources in a Git checkout. The [replay guide](lean/lean-4.34.1/proofs/README.md) lists the expected counts and warning exceptions for 2,474 distinct source paths.

### Long-range spin glasses

The [theorem guide](papers/spin-glass/attachments/VERIFICATION.md) links the statements to their Lean proofs and checked types. The [formula index](papers/spin-glass/attachments/FORMALIZATION.md) covers the numbered displays and both appendices. For the general [finite-variance result](lean/lean-4.34.1/proofs/spin-glass/Disorder.lean) the two exterior signs use the same disorder. Under symmetry the [fixed-exterior oscillation](lean/lean-4.34.1/proofs/spin-glass/GibbsEquations.lean) holds almost surely at all sites of the selected exhaustion.

From `lean/lean-4.34.1/`, check the sources with the first command. After preparing Mathlib as [above](#main-project-and-qrs), run the second for the proof build, axiom audit and kernel replay.

```sh
python3 proofs/verify.py spin-glass --plan-only
python3 proofs/verify.py spin-glass -j 2
```

The [Lean 4.37.1 cold replay](lean/lean-4.34.1/proofs/spin-glass/checks/lean-4.37.1/README.md) compiled all 211 modules, audited all 186 named endpoints, and matched 3,708 local declarations in the kernel.

The [historical Windows runs](lean/lean-4.34.1/proofs/spin-glass/checks/windows-2026-12-17-full/README.md) rebuilt 211 modules from committed files and from an unpacked source archive, with warnings treated as errors. The import audit and Lean kernel replay agreed on all 3,685 local declarations. The [replay instructions](lean/lean-4.34.1/proofs/spin-glass/REPLAY.md) describe the trusted external dependencies and the checks performed.

<a id="triangle-removal-lean-419"></a>

### Triangle removal

Run the [base project](lean/lean-4.19.0/README.md) for maximum codegree and critical sampling, then the [continuation](lean/lean-4.19.0/Continuation/README.md) with its pinned source selection for the whole-graph comparison. Wider sampling extensions are outside these checks.

### Greedy processes

The sum-free and [hypercube](lean/lean-4.34.1/Response/Cube/Legal.lean) processes choose uniformly among legal additions. The cube proof connects [permutation inspection](lean/lean-4.34.1/Response/Cube/StarRun.lean) to the [stepwise process](lean/lean-4.34.1/Response/Cube/UniformStep.lean) by proving equality of terminal event probabilities. It also checks the [four-cycle equivalence](lean/lean-4.34.1/Response/Cube/Cycles.lean).

#### Endpoint commands

From the repository root with [Lean 4.37.1](lean/lean-4.34.1/lean-toolchain), build both modules before running the combined axiom check.

```sh
cd lean/lean-4.34.1
lake update
lake exe cache get
lake build Response.SumFree
lake build Response.Cube.UniformStep
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Response.SumFree
import Response.Cube.UniformStep

#check Response.SumFree.bennett
#print axioms Response.SumFree.bennett
#check Response.Cube.Sequential.johnson_pinto_steps
#print axioms Response.Cube.Sequential.johnson_pinto_steps
LEAN
```

#### Recorded verification

The sum-free endpoint has a [Lean 4.37.1 Lake build and axiom audit](lean/lean-4.34.1/proofs/sumfree-4.37.1/README.md). The hypercube endpoint and facade have a separate [Lean 4.37.1 Lake build and axiom audit](lean/lean-4.34.1/proofs/cube-4.37.1/README.md).

The checks cover `Response.SumFree.bennett : Response.SumFree.Bennett` and `Response.Cube.Sequential.johnson_pinto_steps : Response.Cube.Sequential.JohnsonPintoSteps`.

The Bennett check rebuilt the core and combined theorem from an empty verification directory. The cube check covered 136 modules, including the transfer to the stepwise law. Both checks reported only the three axioms above. The original verification compared the defining and final modules byte for byte with the recorded versions.

## Release acceptance

1. Compare each Lean statement with the paper’s sampling law, quantifiers and hypotheses. Review how the proof returns to the original model. The process toolbox is expository.
2. Check the linked definitions, proof dependencies, certificates and toolchain pins at the same revision.
3. Rebuild the relevant project and inspect its axiom report. Check any allowed upstream warnings against the exact source hashes listed for that proof.
