# Independent checks of the 3-SAT calculation

[Manuscript](../sat3.pdf#page=7) · [Proof sources](SOURCE-INDEX.md) · [Lean coverage](../../../VERIFICATION.md#random-3-sat)

Use the integer replay for the packaged arithmetic checks. The [reference computations](#reference-computations) reproduce the original thirteen programs in a different environment. Both use the [input manifest](#reference-inputs); neither verifies the validity of the analytic error estimates.

## Integer replay

From this directory, use an isolated 64-bit Python environment with NumPy 2.3.5 installed and assertions enabled.

```sh
python3 -I -B replay.py
```

[The runner](replay.py) checks the SHA-256 hashes of 15 inputs before loading any of them and stages just these files in a temporary directory. It checks the copies of the prior table and the discrete arm. [The orbit proof](planting/INTEGER-ORBIT.md) starts at the prescribed initial law, runs 105 updates, checks invariance and bounds all ten Schur rows. The program requires the 72 fresh intervals to fit the tables used in the later stages. It reads the two literals from `verify_null_arm.py` without importing its interval library. The final stage checks the 23 middle and 18 high boxes using a shared integer kernel. Only a final `PASS phase=full scripts=10` records the entire computation. The other modes are for diagnostics.

Two independent runs on Windows AMD64 with CPython 3.14.4 and NumPy 2.3.5 completed in 530.59 and 529.47 seconds. The first used the original directory layout. The second used this release runner. Every non-timing output line agreed. The ten Schur rows had maximum upper bound $0.960524939881$. The 23 middle and 18 high boxes had respective worst upper numerators $-1839925$ and $733301632323$ in units of $10^{-12}$. A separate preflight rejected disabled assertions.

This route uses the same analytic quadrature inequality and the same restriction to **actual channel vectors** in the arm replacement. Running it cannot check those analytic steps or the probabilistic comparison. The original thirteen-program route remains available below.

## Reference computations

Use the four directories below relative to this file. The two scripts named **verify_null.py** and the two named **verify_mixed.py** are distinct. The [input manifest](#reference-inputs) identifies the files by digest.

    S="$PWD/planting"
    N="$PWD/estimates"
    P="$PWD/sign"
    A="$PWD/derivative"

With **S**, **N**, **P**, **A** set to the four absolute directories above, use Python 3 with assertions, python-flint 0.9.0, NumPy, SciPy, x86-64 extended-precision long double, ordinary IEEE binary64 BLAS, no fast-math. The [high moment boxes note](estimates/HIGH-POSTERIOR.md) records its reference versions. In a POSIX shell:

    set -eu
    export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
    export PYTHONPATH="$S:$N"
    python3 -B "$S/verify_transverse.py"
    python3 -B "$A/verify_null.py"
    python3 -B "$P/verify_null.py"
    python3 -B "$S/verify_null_arm.py"
    python3 -B "$S/verify_middle.py"
    python3 -B "$N/verify_rows.py"
    python3 -B "$N/verify_mixed.py"
    python3 -B "$P/verify_moving.py"
    python3 -B "$P/verify_poles.py"
    python3 -B "$S/verify_kappa_caps.py"
    python3 -B "$N/verify_fine.py"
    python3 -B "$S/verify_mixed.py"
    python3 -B "$N/verify_high.py"

Leave **kappa_caps.json** and **mixed_caps.json** next to the corresponding scripts in S. Compare the moment data in the downstream checkers to the outward table in the [selected-orbit bounds](planting/TRANSVERSE.md). The copied intervals must enclose the corresponding computed entries. The two mixed-band checkers call the fine cut with their **actual** parameters; running its demonstration alone does not replace those calls. The integer and Arb calculations and the floating-point checks have different error accounts. For truncation, IEEE slack and solver proposals, read the [middle-box notes, §4](planting/MIDDLE.md), [moment caps](planting/KAPPA-CAPS.md), [mixed cuts](planting/MIXED-CAPS.md), [tail bounds](estimates/FINE-CUT.md) and [high boxes](estimates/HIGH-POSTERIOR.md). Do not replace the continuous inequalities by checks on the mesh points alone.

Internal cross-checks include a separate replay of the selected moments, the low, middle and high certificates, the mixed caps and the two-pole certificate. Representative diagnostic values are a ten-row bound below $.960525$ for the selected orbit, maximum pre-pad score bound about $-1.88949\cdot10^{-6}$ for the mixed cuts, maximum padded price about $.738535$ for the high boxes, and interpolation slack above $.0076$ for the two-pole comparison. These are diagnostics, not stand-alone proofs. The maximum arguments, matching construction, exchanges of limits and graph transfer are mathematical proof steps; successful execution alone does not certify them.

## Checking the interfaces

From this directory, with assertions enabled, save the transcript of the first step and compare the moment bounds with every downstream copy.

```sh
python3 -B planting/verify_transverse.py > transverse.log &&
python3 -B check_inputs.py < transverse.log
```

There are 72 moment orders in the input. The six tables use 72, 18, 72, 72, 36 and 72 of them respectively. All 342 intervals enclosed the corresponding output of the first step. The two copies of the discrete arm law agreed entry by entry. The comparison also rejected a transcript with the lower endpoint of moment one changed to zero, and rejected an empty transcript.

## Execution record

All thirteen reference programs exited successfully with their assertions enabled. The input source and data bytes matched the digests in the input manifest. The following values are useful for comparing implementations.

| Calculation | Observed diagnostic |
|---|---|
| Selected orbit and derivative test | Largest of the ten Schur bounds below 0.960525 |
| Independent arm approximation | Thinning error below 0.0000152 |
| Mixed stationary boxes | Largest upper bound before the final allowance about $-1.88949653\,10^{-6}$ |
| Two-pole interpolation | Minimum margin above 0.00763 |
| High posterior | Maximum with allowance 0.7385343306372276 |

The second execution used Windows x86-64. The ordinary CPython build supplied python-flint 0.9.0. Its NumPy build gave no extra precision for long double. For the middle, fine, two cap and high calculations, the MSYS2 UCRT64 build of Python 3.14 with NumPy 2.5.5, SciPy 1.18.1 and OpenBLAS 0.3.34 supplied extended precision. The measured machine epsilons were $2^{-63}$ and $2^{-52}$. OpenBLAS and OpenMP used one thread each. These five executions used a local adapter between the two Python builds. It forwarded the Arb operations to the original process, retaining the interval objects there. Only explicitly requested conversions to floating point used binary64. The stored checker sources were unchanged. For a single Python environment use the original [reproduction instructions](#reference-computations).

## Formal checks

[Arm.lean](../../../lean/lean-4.34.1/Response/SAT/Arm.lean) and [Site.lean](../../../lean/lean-4.34.1/Response/SAT/Site.lean) handle arbitrary finite list lengths and independent input laws on $[0,1]$. The mean of each list product equals the product evaluated at the input means. Consequently weighting by $W(P)/W(X)$ has total mass one and the weighted mean of $g(P)$ is $g(X)$ when $W(X)>0$. The proof includes zero posterior weight. The scalar identity at a port is also checked. These results do not suffice for the graph or threshold claims.


[Mixed moment determinacy](../../../lean/lean-4.34.1/Response/SAT/Moments.lean) holds for all probability measures on the square. [Stationarity](../../../lean/lean-4.34.1/Response/SAT/Maximum.lean) uses the derivative formula of §3 as an input and proves equality of the two measures. [Compactness and the five ranges](../../../lean/lean-4.34.1/Response/SAT/Compact.lean) combine this with weak compactness and exact rational comparisons at the seams. The theorem `no_gain` still assumes the score continuity, feasible update and directional derivative, and the five estimates. It does not import numerical output.

## Independent integer alternative

Run both commands from the same directory as this page. Keep the default integer mode.

```sh
python3 -B planting/verify_integer_caps.py
python3 -B planting/verify_integer_matrix.py
```

All 19 grid caps passed. Rebuilding the kernel from the 3,844 ordered arm pairs and checking all 23 boxes yielded worst upper bounds of $-9434025$, $-22383867$ and $-1839925$ in units of $10^{-12}$ for the three grids in [the independent calculation](planting/INTEGER-MATRIX.md). These two programs give an additional check of the middle ranges. They still use the analytic tail estimates, prior bounds and arm replacement, and do not address the high range on their own.

The [cap arithmetic](planting/INTEGER-CAPS.md), [Poisson-arm replacement](planting/INTEGER-ARM.md) and [high posterior estimate](planting/INTEGER-HIGH.md) have also been checked by the integer route. The combined thinning error was at most $1.5091795492\cdot10^{-5}$. The combined matrix run reproduced all 23 middle boxes and passed all 18 high boxes. For $M\ge .393$ under the high-price condition the largest upper numerator was $733301632323$ in units of $10^{-12}$. The preceding six-box estimate covers the range up to and including $.393$. The integer calculation uses its own bounds and grids, so its reported maximum need not agree with the original floating-point maximum.

```sh
python3 -B planting/verify_integer_arm.py
SAT3_FAST=0 python3 -B planting/verify_integer_high.py --all
```
The arithmetic checks still depend on the selected prior and the analytic comparison. They do not prove those premises.

## Optional three-face check

[The alternative proof](planting/ONE-BOX-THREE-FACES.md) changes the low and intermediate sign tests. Run it separately from the original replay.

```sh
SAT3_FAST=0 python3 -B planting/verify_faces.py
```

A fresh execution in a directory with just [this script](planting/verify_faces.py), [the integer matrix routine](planting/verify_integer_matrix.py), [the caps](planting/verify_integer_caps.py) and [the arm table](planting/verify_null_arm.py) exited successfully. The latter three files agreed byte for byte with the integer replay inputs. The new script has SHA-256 `ae2f8fb5143c8fd68e45ebe952730db6dbc9a97515a81814afc83690c753ca95`. On the same positive integer scale of one trillion the run gave 995080515936 for the homogeneous bound and −1105148, −30954381, −1890981 for the three faces. This checks the numerical step. The comparison of the true arms with the finite table is an independent analytic estimate.


## Reference inputs

SHA-256 of the exact file bytes used for the reference computations. These are the inputs checked by [the replay runner](replay.py).

| File | SHA-256 |
|---|---|
| [derivative/verify_null.py](derivative/verify_null.py) | `0f703477cddded7dad6153ea2a12028ac1702036db7a292cd260d22b12dbe2c7` |
| [estimates/verify_fine.py](estimates/verify_fine.py) | `e7fbfc03b9f138179f311c36ef4577b50b1cc7cdd26571873b8d5922ddcc4c98` |
| [estimates/verify_high.py](estimates/verify_high.py) | `1ea64d60ea97decae7d6d07fb9760cb3cdb9bf6e0173557613646d3452a1af9b` |
| [estimates/verify_mixed.py](estimates/verify_mixed.py) | `487b99318f3d1cf72e9bf743db46c8fcdedd0739802e75bcb48c9b082d5fa73d` |
| [estimates/verify_rows.py](estimates/verify_rows.py) | `8f24a873873e7d3d04f39e752263b6f6eae5d50140cdeff582f72dbd64815014` |
| [planting/kappa_caps.json](planting/kappa_caps.json) | `568faf2888e3d23c63a910820f73ba99938ad4478fdc0f608afb9a4b214913c3` |
| [planting/mixed_caps.json](planting/mixed_caps.json) | `52c08d95cf316705d6b5cd68babdb2522c636f562a208a68167b59e7d7927ebe` |
| [planting/verify_kappa_caps.py](planting/verify_kappa_caps.py) | `2d0cc8cf00bb74d44d068f3b9c420768358163e38ac8b832c73fd9bbdaac7e17` |
| [planting/verify_middle.py](planting/verify_middle.py) | `ee574ff0dda3f5ddbf832e83fa1e498fef6a3478ef5497280cdbb9d19cbccd60` |
| [planting/verify_mixed.py](planting/verify_mixed.py) | `53c6d9442a3ceed18197d8718a45998ed79e493996d35642290ef151a757853d` |
| [planting/verify_null_arm.py](planting/verify_null_arm.py) | `58b19eac2b55e61c24a7e64a100848eb5b27fe3f4d0c747c768a2fdc7fd16f3c` |
| [planting/verify_transverse.py](planting/verify_transverse.py) | `b8f73829d2f452662a54ae0b187636365aa402456b80a05d037e86e0fec64249` |
| [sign/verify_moving.py](sign/verify_moving.py) | `ba346f7eb622cda2f16b1dc5ab983a4b89200f25db5b1fd549c906eaf8699b7c` |
| [sign/verify_null.py](sign/verify_null.py) | `999e18268397153728cca377b0a28082722bdefc997c07bd7282b7b47265527e` |
| [sign/verify_poles.py](sign/verify_poles.py) | `001bc4875c7be88149045ffc4c0ab567389ab25ff444ca59c13a69023c1a0759` |
