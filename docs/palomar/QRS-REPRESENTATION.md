# Query–Response Systems

[Challenge](../../Challenge.lean) · [Solution](../../Solution.lean) · [Comparator](../../comparator.json) · [Metadata](../../formalization.yaml)

One comparison covers 23 theorems from the paper and its verification
supplement. The table links to the detailed correspondence for each part.

| Part | Targets | Question |
| --- | ---: | --- |
| [§§1–3, finite responses](#when-can-records-be-changed-without-changing-the-response) | 7 | Which changes of record preserve every additive response? |
| [§5, posterior moments](../../Palomar/Moments/README.md) | 7 | Which moments determine the observation after selection? |
| [§6, Gram comparisons](../../Palomar/Gram/README.md) | 8 | When can a common insertion amplify a difference? |
| [Verification supplement, error propagation](../../Palomar/Compression/README.md) | 1 | Can one finite compression rule control errors on every binary tree? |

## When can records be changed without changing the response?

A statistician may observe a fine record, then randomize or forget part of
it. Suppose a second procedure selects records according to their hidden
answers and reports an output. Which record changes still work for **every**
such procedure? A test that accepts one answer tuple at a time suffices.
It gives an exact condition on joint masses, including when testing a
single marginal would give a wrong answer.

The [Challenge](../../Challenge.lean) begins with the seven results below. The
[Solution](../../Solution.lean) imports the proofs from the QRS library.
The [paper and proofs](https://github.com/ChanTinPing/QRS/blob/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/qrs/standalone/theory-body.tex)
were released together on 15 December 2026. The theorem headings in this
part of the manuscript are unnumbered.

| Manuscript | Full theorem name | What the comparison checks |
| --- | --- | --- |
| [§1, Representation](https://github.com/ChanTinPing/QRS/blob/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/qrs/standalone/theory-body.tex#L26-L36) | `Response.QRS.merge_iff_unique_table` | Separate additivity is equivalent to existence and uniqueness of a nonnegative table. The slot set and each input alphabet are finite. Empty slot families are allowed. Outputs may be infinite. |
| [§1, rejection construction](https://github.com/ChanTinPing/QRS/blob/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/qrs/standalone/theory-body.tex#L38) | `Response.QRS.realizeColumn_total` | For finite outputs, adjoining a rejection outcome and using the same scale in every column gives total mass one. |
| §1, recovering the response | `Response.QRS.realize_weighted` | Multiplying by the common scale recovers every original output coordinate. Only the mass table is unique. |
| [§2, Universal test (2) ⇔ (3)](https://github.com/ChanTinPing/QRS/blob/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/qrs/standalone/theory-body.tex#L40-L60) | `Response.QRS.universal` | Fix the fine and coarse tables $p,q$, weights $w$ and a coarse record $b$ before testing. All one-output merging tests commute with that change at $b$ exactly when every completed answer tuple has the required weighted mass. |
| §2, (3) ⇒ (1) | `Response.QRS.MergeLaw.joint_transport` | Given that mass identity, every vector response commutes. Taking the output alphabet to be a singleton gives (1) ⇒ (2). |
| [§2, independent randomizations](https://github.com/ChanTinPing/QRS/blob/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/qrs/standalone/theory-body.tex#L62) | `Response.QRS.MergeLaw.transport` | The change factors by slot. Fine record sets are finite and answer sets may be infinite. The proof works for arbitrary nonnegative weights, including stochastic matrices. It does not replace a dependent joint law by independent marginals. |
| [§3, conditioning and refinement](https://github.com/ChanTinPing/QRS/blob/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/qrs/standalone/theory-body.tex#L64-L73) | `Response.QRS.calibrated` | For finite outputs and fine records, assume the output mass identity and positive coarse mass. Weighting by each fine branch's surviving mass gives total weight one and the correct posterior average, including zero-weight branches. This is the local identity used for the paper's global coupling across coarse records. |

## Proof and relation to earlier work

[Foundation](../../lean/lean-4.34.1/Response/QRS/Foundation.lean) restricts
each coordinate to a ray. Nonnegativity gives monotonicity, and integer
bounds give homogeneity without assuming continuity. Expanding in point
masses determines the table. [Records](../../lean/lean-4.34.1/Response/QRS/Records.lean)
interchanges two finite sums. [Coarse](../../lean/lean-4.34.1/Response/QRS/Coarse.lean)
tests each tuple separately for the converse. [Post](../../lean/lean-4.34.1/Response/QRS/Post.lean)
shows why a branch of mass zero contributes zero even after normalization.

Finite multilinear expansion and comparison by garbling are classical.
[Blackwell (1953), pp. 265–272](https://doi.org/10.1214/aoms/1177729032)
provides the comparison-of-experiments background. Here the condition is a
coordinate identity for the given weights. After selection those weights
must be adjusted for surviving mass. This configuration makes no priority
claim and does not formalize the general Blackwell order or any asymptotic
application. The [metadata](../../formalization.yaml) records the roles of
the author and AI systems, the source release and the review status.
