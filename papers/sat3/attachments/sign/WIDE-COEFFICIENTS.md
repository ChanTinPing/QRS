# Optional wide internal arithmetic for the signed face matrix

This does not change the sign theorem, matrix dimensions, 62-arm law,
final 37-bit and 47-bit coefficient quantization, 42-bit reduction,
or the original replay. It only replaces the internal recurrence grid
$2^{-108}$ with $2^{-384}$ when opted into. The separate patch leaves
108 bits as the default.

The original [integer matrix argument](../planting/INTEGER-MATRIX.md#1-matrix-in-raw-moment-coordinates)
uses a disk estimate to propagate a small error on the narrow grid. For
the wide option the recurrence can instead be paid entirely in real
variables. For the first $N\le99$ coefficients give a row the mass
$$
 \|x\|_{1/2}=\sum_{j<N}2^{-j}|x_j|.
$$
The backward shift has price at most $1/2$. When $|p|,|q|,|v|\le1$,
the triangular equation $y_j=p x_j+q x_{j-1}+v y_{j-1}+e_j$
gives
$$
 \|y\|_{1/2}\le3\|x\|_{1/2}+2\|e\|_{1/2}.
$$
Let the three rounded parameters each differ by at most $\delta$
and the per-entry floor error be at most $\delta$. Exact row $i$
has mass at most $2\cdot3^i$. Subtract the exact and rounded equations,
pay the parameter errors on the exact rows, then induct. After $i$
steps the difference has mass at most $16(i+1)3^i\delta$.
In the geometric initial row, view the rounded and exact rows as one
backward-shift solve with their shared unit term at zero; this costs at
most $6\delta$. For the signed two-term initial row the cost is at most
$2\delta$. Both fit the stated starting budget.

Extracting entry $j$ multiplies the bound by at most $2^j$. At
$i,j\le98$ with $\delta=2^{-384}$, the entry error is smaller than
$2^{-118}$. For the literal arm ratios $U,V,C$, the numerators are
nonnegative and sum to the common positive denominator; direct scaled
flooring supplies the parameter error budgets. The minus row negates
the rounded $V$ for the negative parameter, charging the same error.
These statements are checked in
[FaceWeightedRows](../../../../lean/lean-4.34.1/Response/SATSign/FaceWeightedRows.lean),
[FaceSeries](../../../../lean/lean-4.34.1/Response/SATSign/FaceSeries.lean) and
[FaceWideArm](../../../../lean/lean-4.34.1/Response/SATSign/FaceWideArm.lean).
What is verified here is the signed coefficient recurrence and its error,
not the subsequent grouped complement, full matrix, or final sign
conclusion in the Lean kernel.

## Optional replay, without changing the checkout

From the root of the release checkout (Bash):

~~~sh
tmp=$(mktemp -d)
cp papers/sat3/attachments/planting/verify_{integer_matrix,integer_caps,null_arm,faces}.py "$tmp"/
patch -d "$tmp" -p1 < papers/sat3/attachments/sign/wide-coefficients.patch
(cd "$tmp" && SAT3_WIDE_COEFF=1 SAT3_FAST=1 OPENBLAS_NUM_THREADS=2 python3 -B verify_faces.py)
~~~

You can omit SAT3_FAST to use integer NumPy throughout; in fast mode
all BLAS inputs and every partial integer sum are checked to stay in the
exact representable range. The wide execution gave the following upper
numerators, in units $10^{-12}$:

| Check | Original 108 bits | Wide 384 bits |
|---|---:|---:|
| Low homogeneous Schur | 995080515936 | 995080515933 |
| Low upper face | -1105148 | -1105148 |
| Mixed lower face | -30954381 | -30954381 |
| Mixed upper face | -1890981 | -1890981 |

Neither path changes the outer quantifiers. The original NumPy/Lean
three-face comparison in the sign README still uses the original 108-bit
matrix; the optional wider matrix is a separately checked alternative.

## Assembly error, checked separately

[FaceGroupedRows](../../../../lean/lean-4.34.1/Response/SATSign/FaceGroupedRows.lean) bounds
the nonnegative plus-row partial masses by the exact $1-V$ or its inverse,
using one finite geometric triangular solve. The normalized group
may be a sum over a finite window or the complement of such a sum. This
covers the different high-output grouping without assuming it equals
the low-output partition. If the relevant denominator (the approximating one for the ratio,
the exact one for the product) is at least $7\cdot10^{-11}$, the error bound used for
each normalized grouped coefficient is $2^{-76}$.

[FaceLimbBlocks](../../../../lean/lean-4.34.1/Response/SATSign/FaceLimbBlocks.lean) multiplies
the literal signed 19-/21-bit limbs, verifies the four shifts $42,23,21,2$
for each batch, and charges at most 32 units on the $2^{-42}$ grid for
at most eight batches. The two weighted-dot lemmas use the actual
sum of arm-pair masses of one: only the fresh per-entry Q quantization
cost is multiplied by 3,844. Given the stated per-coefficient rounding
and magnitude conditions they produce $10^{-10}$ per raw sign and
$5\cdot10^{-11}$ per grouped entry. The $10^{-10}$ raw costs add for
the two signs.

[FaceRawNormalize](../../../../lean/lean-4.34.1/Response/SATSign/FaceRawNormalize.lean)
then accounts for the two separate floors by $4W_i$ before
symmetrization, with no matrix positivity assumption. Its bound,
specialized in [FaceMatrixBudget](../../../../lean/lean-4.34.1/Response/SATSign/FaceMatrixBudget.lean),
gives the stated $0.00006$ backup payment at dimension 2,496 when
the per-entry two-sign error is at most $2\cdot10^{-10}$.
The Lean argument here is a statement about matrix assembly with
explicit coefficient and mass hypotheses. It does not by itself
identify the analytic operator with this surrogate, certify the
actual array construction in the kernel, or pay the cut/tail estimate.

## Negative complements

[FaceTailPoint](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailPoint.lean) proves the
convex perspective used by [FINE-CUT (2)](../estimates/FINE-CUT.md#1-the-signed-tail).
[FaceTailJensen](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailJensen.lean) then bounds
the Jensen difference against its linear majorant under a real probability
law supported on the unit interval. Its third pointwise bound needs no
differentiation: with $A=t+1>0$, $u=1-x$, the elementary inequality
$\exp(Au-1)\ge Au$ gives $u\exp(-Au)\le1/(e A)$.
[FaceTailPrior](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailPrior.lean) verifies the
actual $41/100$ prior-odds bound using only the first 32 consecutive
moments and the inverse cap, paying every higher moment by the
half-tail lemma. The 32-entry integer price is checked inside Lean.
[FaceTailIntegral](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailIntegral.lean) assembles
the three prices under the product law, with the Jensen gap as an explicit
input. [FaceTailGeometric](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailGeometric.lean)
proves the infinite suffix estimates for the squared and reciprocal-index
sums by telescoping $e_n=v_n-v_{n+1}$.
This neither assumes nor supplies the identity of the true negative
operator with that gap; the coefficient-to-operator identity and
finite tail arithmetic remain separate obligations.
