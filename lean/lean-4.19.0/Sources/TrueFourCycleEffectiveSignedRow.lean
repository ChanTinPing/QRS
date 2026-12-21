module

public import TrueFourCycleEffectiveSignedColumn
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
open scoped BigOperators
noncomputable section

/-- The reversed ordered arm needs a row bound, using contraction for
the transposed propagator, not an assumption of equal ordered kernels. -/
theorem signed_row_bound_from_left_mixing
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (F E : Matrix I I ℝ) {C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hF : ∀ i j, |F i j| ≤ C/(Fintype.card I : ℝ))
    (hE : ∀ v, vectorTwoNorm (Eᵀ *ᵥ v) ≤ P*vectorTwoNorm v) (i : I) :
    rowAbs (F*E) i ≤ P*C := by
  have H := signed_column_bound_from_right_mixing Eᵀ Fᵀ hC hP
    (fun a b => hF b a) hE i
  rw [← Matrix.transpose_mul] at H
  exact H

#print axioms signed_row_bound_from_left_mixing
end
end JSP960.TrueFourCycle
