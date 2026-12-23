# Gram comparison for a common linear insertion

[QRS paper](../../docs/palomar/QRS-REPRESENTATION.md) · [Shared Challenge](../../Challenge.lean) · [Proofs for this part](Solution.lean) · [Comparator](../../comparator.json) · [Metadata](../../formalization.yaml)

A matrix $M$ maps input mass columns to output mass columns. Input and output pairings come from compatibility matrices $A$ and $C$. The finite criterion relates matrix order to two nonlinear quantities used to compare observations. In the raw comparison the signed coefficients are unchanged. In the selected comparison both posterior and prior columns are normalized after applying $M$, and the coefficients are reweighted within each prior label. [Query–Response Systems, §6](https://github.com/ChanTinPing/QRS/blob/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/qrs/standalone/theory-body.tex#L132) · [Gram-check attachment](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/qrs/attachments/GRAM-CHECK.md)

## Matrix test and statement correspondence

For $r>0$, write $B=M^\top CM/r$. The two forward tests are
$B-A\succeq0$ and $(Be)(Be)^\top-B\succeq0$ for an anchor $e$. Positive semidefiniteness is a quadratic inequality on all signed columns. It also imposes symmetry. The scale $r$ sets the units for comparing forms. The retained mass is separately defined as $t(p)=\mathbf1^\top Mp$.

| Mathematical result | Compared Lean declaration | Hypotheses and conclusion |
| --- | --- | --- |
| Unit-anchor criterion | `Response.QRS.Gram.anchor_iff` | For symmetric $B$ and $e^\top Be=1$, the residual is positive semidefinite exactly when $z^\top Bz\le0$ on $z^\top Be=0$. The forward comparison can also use a suitable unnormalized anchor. |
| Raw comparison | `Response.QRS.Gram.raw_response` | The two matrix tests give factor one for the finite quadratic form with kernel $-\log(p_i^\top A p_j)$ and signed coefficients summing to zero. It requires $p_i^\top A p_i>0$ and $p_i^\top Be>0$. The matrix $M$ and input coordinates may have either sign. The output evaluates the pulled images $Mp_i$ with the original coefficients. |
| Barycentre after selection | `Response.QRS.Gram.response_balance` | For nonnegative $M$, columns and weights with $\sum_i w_i p_i=x$ and $t(x)>0$, the new weights $w_i t(p_i)/t(x)$ sum to one and have mean $Mx/t(x)$ after normalization. The original weights need not sum to one. This statement uses no matrix test. |
| Selected comparison | `Response.QRS.Gram.response_energy` | The two matrix tests compare energies with kernel $u\log u$, with $u$ the pair compatibility divided by the corresponding prior-pair compatibility. Columns and $M$ are nonnegative, input posterior diagonals are nonnegative, and input prior diagonals are positive. The signed vector moment vanishes within each prior label. The output energy lies between zero and the input energy. |
| Algebraic scale test | `Response.QRS.Gram.Scale.step_iff` | For symmetric $A,C$, a positive direction of $A$ and a negative direction of $P=M^\top CM$, some $r>0$ with $P-rA\succeq0$ exists exactly when $A[z]\ge0$ implies $P[z]\ge0$ for every signed $z$. |
| Raw converse | `Response.QRS.Gram.Probe.raw_iff_step` and `Response.QRS.Gram.Probe.LocalRaw.contracts` | With $ss^\top-C\succeq0$, a strictly positive base column with positive input and pulled-back diagonals and positive terminal orientation, and an indefinite pullback as specified, a bound for all finite admissible raw lists forces a positive comparison scale. For `LocalRaw.contracts` the base needs just the two positive diagonals under the same guard and indefiniteness hypotheses. A bound may depend on the $A$-orthogonal direction but must cover every centered finite list on the local line. The resulting global factor is one for endpoints with positive input diagonals and positive terminal orientation, even for signed coordinates. The comparison omits the more general reverse-map and growth results and the multistep rate in the supplement. |
| Calibrated converse | `Response.QRS.Gram.Probe.trials_iff_step` | Under the terminal guard, positive prior diagonals, negative pullback direction, nonnegative $M$, a strictly positive probability prior, and nonnegative input diagonals on strictly positive probability columns, a finite amplification bound for every pair of calibrated finite experiments at that one prior is equivalent to the positive matrix comparison scale. |

### Domain of the global raw converse

In `Raw`, each input column has positive coordinates and a positive input
diagonal, and each image has positive terminal orientation. The test does
not separately require every pair of columns to have positive compatibility.
For both input and output, `logCost` uses Lean's real logarithm on all of
$\mathbb R$. At zero the cost is zero. For $t<0$ the cost is $-\log |t|$.
Thus the quantified bound in `raw_iff_step` is read with this convention
even before the comparison scale has been obtained.

For a calibrated pair, the coefficient is the difference of the two record weights. Both experiments have the same prior. Forward selection can have several labels and can kill a row. A killed row has zero output weight, so the totalized division there does not contribute to the energy. The forward theorems do not require invertibility. The converse uses either all finite lists or all pairs of finite experiments, with no fixed support-size bound. It requires a negative witness of the pullback. A rank-one pullback can collapse all discrepancies and is outside the stated converse. The comparison also leaves outside the broader arbitrary-prior-law integration and the variant using tests only on reachable outputs. [Proof and scope](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/sat3/attachments/model/GRAM-PROJECTION.md)

## Prior work and provenance

Schoenberg's work provides classical background for kernels controlled by positive quadratic forms. The forward proof here uses explicit Gram coordinates and tensor powers, with one-end terms canceled by centering or calibration. The positive comparison scale is a quadratic implication of the type studied in the S-lemma literature. The reverse direction here extracts that implication from local logarithmic energies and calibrated probability experiments. [Schoenberg](https://doi.org/10.1090/S0002-9947-1938-1501980-0) · [Pólik–Terlaky](https://doi.org/10.1137/S003614450444614X)

The public QRS release on December 15, 2026 contains the manuscript, the Gram-check attachment and these Lean proofs. Chan Tin Ping initiated the programme and contributed its conceptual framing and choice of queries. ChatGPT and Codex contributed mathematical arguments, Lean formalization, computational checks and manuscript preparation. The Solution exposes the original declarations. [Publication snapshot](https://github.com/ChanTinPing/QRS/tree/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/qrs) · [Verification scope](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/qrs/attachments/VERIFICATION.md#gram-comparisons) · [Lean licence](../../LICENSE-SCOPE.md)
