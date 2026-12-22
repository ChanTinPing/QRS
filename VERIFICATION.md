# Verification guide

[Collection](README.md) · [All papers](papers/README.md) · [Lean projects](lean/README.md) · [Reproduction](#reproduction) · [Release checks](#release-acceptance)

## Coverage

For this module edition, use the [Lean 4.37.1 statement index](docs/palomar/README.md)
and the [checks by configuration](docs/palomar/ACCEPTANCE.md). Earlier build
receipts linked below apply to their recorded source revisions. They predate
the new module boundaries and compact 3-SAT certificates.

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

The [Lean 4.37.1 theory replay](lean/lean-4.34.1/proofs/qrs-4.37.1/README.md) compiled all 80 modules in an empty directory. An [audit using private imports](lean/lean-4.34.1/proofs/qrs-4.37.1/AuditTheory.lean) checked the 1,121 theorems defined in the 74 QRS modules. The [transcript](lean/lean-4.34.1/proofs/qrs-4.37.1/MODULE-REPLAY.txt) records only the three standard axioms. The earlier count of 1,019 used a namespace filter before the module migration.

The [QRS library](lean/lean-4.34.1/Response/QRS.lean) passed strict compilation and a fresh import of 80 modules under Lean 4.34.1 at the [recorded revision](papers/qrs/attachments/VERIFICATION.md#build-record). The [verification index](papers/qrs/attachments/VERIFICATION.md#verification-index) gives each theorem’s hypotheses, Lean name and scope. Each application has its own verification record.

## Random 3-SAT

### Original-model endpoint

[`strict_threshold_actual`](lean/lean-4.34.1/proofs/sat3/SATReverseThresholdActual.lean) proves that the probability of satisfiability tends to one below the threshold and zero above it. It covers signed clauses on three distinct variables sampled with or without replacement. The theorem leaves equality open.

### Clean release build

For the module edition see the [current reproduction commands](lean/lean-4.34.1/proofs/sat3/README.md#lean-4371-module-edition).
The [module edition audit](lean/lean-4.34.1/proofs/sat3/checks/module-4.37.1/README.md)
matched all 2,770 selected sources to the recorded Git revision. The nine
threshold and model checks used only the three standard axioms.
Regenerating all 625 certificates from the archived inputs and packing
36,426,911 words reproduced the 271,498,611 checked-in bytes. The
[separate comparison of row 79](lean/lean-4.34.1/proofs/sat3/README.md#checking-one-matrix-row)
also passed for all 2,496 signed entries.

The [three Lean arithmetic replays](papers/sat3/attachments/sign/README.md)
ran against the standalone library on Windows. The orbit entered the
specified box in all 72 coordinates at step 105 and the invariance check
passed in all 72 coordinates. The two native executables returned the
three expected face scores after 110 sweeps (`-1105148`, `-30954381`,
`-1890981`) and both tail numerators (`1924557`, `3458659`). These
diagnostics are independent of the two threshold declarations.

#### Earlier releases

The [Lean 4.37.1 replay](lean/lean-4.34.1/proofs/sat3/checks/lean-4.37.1/README.md) verified 2,770 modules from a hash-validated checkpoint, independently replayed both original-model entrypoints in LeanChecker, and passed nine axiom checks. The three paper attachments also passed on the pinned toolchain.

The [Windows build](lean/lean-4.34.1/proofs/sat3/checks/windows-2026-12-15/README.md) compiled all 2,745 project modules from an empty object directory and passed nine axiom checks. Use the [Linux replay instructions](lean/lean-4.34.1/proofs/sat3/README.md) to rebuild the proof.

### Selected proof components

The [3-SAT verification appendix](papers/sat3/attachments/VERIFICATION.md#selected-proof-components) maps the proof to Lean declarations. The [numerical replay](papers/sat3/attachments/CHECKS.md) checks the arithmetic separately.

## Sparse colouring

The [ER proof](papers/er/attachments/VERIFICATION.md) identifies the threshold for each sufficiently large fixed number of colours. The [regular-graph proof](papers/regular/attachments/VERIFICATION.md) determines the typical chromatic number of a uniform simple regular graph for sufficiently large fixed degrees. Both use the [graph colouring replay tools](#graph-colouring-replays).

## Reproduction

To check the selected QRS statements and applications, start at the
repository root and follow the [Palomar project instructions](docs/palomar/README.md#reproduce-one-entry).
For example, `lake build +Palomar.Cube.Challenge +Palomar.Cube.Solution`
builds the two sides of the hypercube entry. The root default target
is `Solution`. The per-paper commands below refer to the older nested
projects and independent replay drivers.

The default build in `lean/lean-4.34.1` covers the shared library. The [graph colouring](#graph-colouring-replays), [3-SAT](#clean-release-build), [triangle removal](#triangle-removal) and [spin-glass](#long-range-spin-glasses) results have separate replay commands.

### Toolchain policy

The root project and both standalone projects pin Lean **4.37.1** and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Keep their build directories separate. The historical receipts below identify the toolchains and sources used in those runs.

### Main project and QRS

With elan and Git installed, start at the repository root. [Lake](lean/lean-4.34.1/lakefile.toml) pins the Mathlib revision.

```sh
cd lean/lean-4.34.1
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 -B audit_all.py
```

The standalone build includes `Response.lean` and all modules below
`Response/`. Its source versions can differ from the SAT-specific files
used by the root project. Keep the two sets of build products separate.

[Audit.lean](lean/lean-4.34.1/Audit.lean) displays selected statements and
checks the declarations visible from the top-level import. It determines
each declaration’s origin by its defining module. Public imports can hide
proofs and private helpers. [audit_all.py](lean/lean-4.34.1/audit_all.py)
therefore imports the full contents of every standalone module and repeats
the check. Both commands reject dependencies outside `propext`,
`Classical.choice` and `Quot.sound`.

| Lean 4.37.1 audit | Modules | Visible declarations | Theorem declarations |
| --- | ---: | ---: | ---: |
| Public import of `Response` | 2,077 | 27,394 | 4,084 |
| Full imports from the source inventory | 2,185 | 34,960 | 25,560 |

The full count includes 7,149 theorems with private names. Both audits
passed with only the three listed axioms. These are declaration counts,
including auxiliary results. The [Palomar index](docs/palomar/README.md)
lists the specific statements selected for comparison.

### Graph colouring replays

From `lean/lean-4.34.1/`, use Python 3.10 or later to check source hashes and imports without Git or Lean. Keep both `Response/` and `proofs/` in place.

```sh
python3 proofs/verify.py er --plan-only
python3 proofs/verify.py regular --plan-only
python3 proofs/verify.py zigzag --plan-only
```

After preparing Mathlib, replace `--plan-only` with `-j 1` to compile and audit the [ER](lean/lean-4.34.1/proofs/er/ERThreshold.lean), [regular](lean/lean-4.34.1/proofs/regular/DotRegularActualFinal.lean) or [Zigzag](lean/lean-4.34.1/proofs/zigzag/ZigzagConjecture10.lean) theorem. Add `--rev HEAD` to read committed sources in a Git checkout. The [replay guide](lean/lean-4.34.1/proofs/README.md) lists the expected counts and warning exceptions for 2,474 distinct source paths.

The [module edition graph checks](lean/lean-4.34.1/proofs/checks/module-4.37.1/README.md)
rebuilt all three source sets. The independent imports checked 8,461 theorem
declarations for ER, 6,638 for regular graphs and 7,258 for Zigzag. The six
named endpoints used only the three standard axioms. The counts overlap
because the papers share modules.

The ER replay and the root Lake project select different copies of
`Response.SATGraph.Sew`. The [standalone copy](lean/lean-4.34.1/Response/SATGraph/Sew.lean)
retains the section variable `[Fintype A]` for `same_inventory`. The
[root project's copy](lean/lean-4.34.1/proofs/sat3/Response/SATGraph/Sew.lean)
omits that unused parameter. The other 910 module paths in the ER lock
agree with the root project's selection. Keep the two build directories
separate when reproducing these checks.

### Long-range spin glasses

The [theorem guide](papers/spin-glass/attachments/VERIFICATION.md) links the statements to their Lean proofs and checked types. The [formula index](papers/spin-glass/attachments/FORMALIZATION.md) covers the numbered displays and both appendices. For the general [finite-variance result](lean/lean-4.34.1/proofs/spin-glass/Disorder.lean) the two exterior signs use the same disorder. Under symmetry the [fixed-exterior oscillation](lean/lean-4.34.1/proofs/spin-glass/GibbsEquations.lean) holds almost surely at all sites of the selected exhaustion.

From `lean/lean-4.34.1/`, check the sources with the first command. After preparing Mathlib as [above](#main-project-and-qrs), run the second for the proof build, axiom audit and kernel replay.

```sh
python3 proofs/verify.py spin-glass --plan-only
python3 proofs/verify.py spin-glass -j 2
```

The [module edition cold replay](lean/lean-4.34.1/proofs/spin-glass/checks/module-4.37.1/README.md) rebuilt all 211 modules with warnings treated as errors. The two passes agreed on 3,710 declarations, including 2,994 theorems and all 186 requested endpoints. Their axiom dependencies lie within the three standard axioms.

The [pre-module Lean 4.37.1 cold replay](lean/lean-4.34.1/proofs/spin-glass/checks/lean-4.37.1/README.md) compiled all 211 modules, audited all 186 named endpoints, and matched 3,708 local declarations in the kernel.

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
