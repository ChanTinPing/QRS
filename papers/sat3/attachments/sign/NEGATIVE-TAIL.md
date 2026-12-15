# Signed negative tail: proofs and replay

The negative query uses the same two prior reads before and after posterior
disclosure. Its scalar signed response is a conditional Jensen difference,
not an arbitrary quadratic direction. The derivation is
[FINE-CUT (2)](../estimates/FINE-CUT.md#1-the-signed-tail).

The Lean entry separates the four obligations.

1. [FaceSeriesEval](../../../../lean/lean-4.34.1/Response/SATSign/FaceSeriesEval.lean) proves
   absolute summability and evaluates the signed row by its triangular
   generating recurrence. [FaceSeriesExpect](../../../../lean/lean-4.34.1/Response/SATSign/FaceSeriesExpect.lean)
   justifies the tensor sum inside the joint integral.
2. [FaceNegativeKernel](../../../../lean/lean-4.34.1/Response/SATSign/FaceNegativeKernel.lean)
   identifies the literal signed tensor coefficients with the conditional
   Jensen difference at a fixed positive arm read. The two report draws
   are independent after fixing their parents. Their respective calibrated
   means imply that their product has the product-prior mean.
3. [FaceTailJensen](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailJensen.lean) and
   [FaceTailIntegral](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailIntegral.lean) prove
   the three negative-row bounds and their independent-arm average.
   [FaceTailPrior](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailPrior.lean) pays the
   actual prior odds by the first 32 stored moments and the inverse cap.
   [FaceTailGeometric](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailGeometric.lean)
   pays the infinite suffix by the difference of consecutive moments.
4. [FaceTailFinish](../../../../lean/lean-4.34.1/Response/SATSign/FaceTailFinish.lean) verifies
   the numerical scalar payments in the paper, conditional on the two
   finite sums satisfying their specified roundoff certificates.

For the finite remainder, the Lean executable checks the same 62 atoms
and the integer selected-prior upper bounds independently:

~~~sh
tmp=$(mktemp)
python3 -B papers/sat3/attachments/sign/export_tail.py > "$tmp"
bash papers/sat3/attachments/sign/replay_tail_native.sh "$tmp"
~~~

This execution returned 1,924,557 and 3,458,659 at denominator $10^{12}$
and passed both shift-tail, lower-coefficient, and finite remainder
guards. Its fixtures are transient. The numbers are an executable
replay, not a kernel proof of these large array sums. Nor do the
fixed-prior row results replace the full true-arm comparison.
