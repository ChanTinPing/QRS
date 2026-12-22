module

public import TrueFourCycleEffectiveSignedPrefixSpokeCentre
public import TrueFourCycleEffectivePhysicalWeightedLink
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The centre norms used only by the positive post-rebase factorial
tail. The signed propagation uses the sharper continuous phase centre,
not an absolute expansion of ordered arms. -/
theorem effective_proxy_signed_centre_norm_bounds
    (R : ℝ→Matrix I I ℝ) (m : I→ℝ→ℝ) {S A B : ℝ}
    (hA : 0≤A) (hB : 0≤B)
    (hRow : ∀ z i,rowAbs (R z) i≤A) (hCol : ∀ z j,columnAbs (R z) j≤A)
    (hm : ∀ i z,z∈Icc 0 S→m i z∈Icc (0:ℝ) 1)
    (hDecay : ∀ i z,z∈Icc 0 S→m i z≤B*Real.exp (-z)) :
    (∀ z∈Icc (0:ℝ) S,‖effectiveMatrixCLM (I:=I) (Real.exp z • R z)‖≤A*Real.exp S) ∧
    (∀ z∈Icc (0:ℝ) S ×ˢ Icc 0 S,
      ‖effectiveMatrixCLM (I:=I) (effectiveNormalizedSpokeCentre R m z)‖≤A^2*B*Real.exp S) := by
  constructor
  · intro z hz
    apply signed_operator_absolute_row_column _ (by positivity)
    · intro i
      simp only [effective_euclidean_matrix_entry]
      simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg z),←mul_sum]
      exact ((mul_le_mul_of_nonneg_left (hRow z i) (Real.exp_nonneg z)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz.2) hA)).trans_eq (by ring)
    · intro i
      simp only [effective_euclidean_matrix_entry]
      simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg z),←mul_sum]
      exact ((mul_le_mul_of_nonneg_left (hCol z i) (Real.exp_nonneg z)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz.2) hA)).trans_eq (by ring)
  · intro z hz
    have hmin : min z.1 z.2∈Icc (0:ℝ) S :=
      ⟨le_min hz.1.1 hz.2.1,(min_le_left _ _).trans hz.1.2⟩
    have hmax : max z.1 z.2∈Icc (0:ℝ) S :=
      ⟨hz.1.1.trans (le_max_left _ _),max_le hz.1.2 hz.2.2⟩
    have H := effective_normalized_spoke_centre_marginals R m z hA hB hRow hCol
      (fun i=>(hm i _ hmax).1) (fun i=>(hm i _ hmin).1)
      (fun i=>(hm i _ hmin).2) (fun i=>hDecay i _ hmax)
    have HH := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmin.2)
      (show 0≤A^2*B by positivity)
    apply signed_operator_absolute_row_column _ (by positivity)
    · intro i
      simpa only [effective_euclidean_matrix_entry,rowAbs] using (H.1 i).trans HH
    · intro j
      simpa only [effective_euclidean_matrix_entry,columnAbs] using (H.2 j).trans HH

#print axioms effective_proxy_signed_centre_norm_bounds
end
end JSP960.TrueFourCycle
