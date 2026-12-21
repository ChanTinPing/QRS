module

public import TrueFourCycleEffectivePhysicalDyson
public import TrueFourCycleEffectiveSignedTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
open scoped BigOperators
noncomputable section
variable {I T : Type*} [Fintype I] [DecidableEq I]

theorem effective_vec_contraction_of_euclidean_op (M : Matrix I I ℝ)
    {δ : ℝ} (hM : ‖effectiveMatrixCLM (I:=I) M‖≤δ) (v : I→ℝ) :
    vectorTwoNorm (M *ᵥ v)≤δ*vectorTwoNorm v := by
  let w := (WithLp.equiv 2 (I→ℝ)).symm v
  have H := ((effectiveMatrixCLM M).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  simpa only [vectorTwoNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
    show ∀ i, (effectiveMatrixCLM M) w i=(M *ᵥ v) i from fun _=>rfl,
    show ∀ i, w i=v i from fun _=>rfl] using H

/-- On a time-dependent physical star, a fixed number of ordinary
marks resolves the endpoint to the flat 1/card scale. This concerns
a prescribed finite word, not the operator norm of the full signed
propagator or a pointwise bound on its identity part. -/
theorem effective_fixed_word_resolves_from_directed_spectrum
    (W : T→Matrix I I ℝ) (ts : List T) {L δ : ℝ} (hL : 1≤L) (hδ : 0≤δ)
    (hW : ∀ t i,rowAbs (W t) i≤L)
    (hR : ∀ t j,columnAbs (W t-flatLinkMatrix) j≤L)
    (hSpectral : ∀ t, ‖effectiveMatrixCLM (I:=I) (W t-flatLinkMatrix)‖≤δ)
    (hLen : δ^ts.length≤(Fintype.card I : ℝ)⁻¹) (i j : I) :
    |(ts.map W).prod i j|≤(1+(ts.length:ℝ)*L^ts.length)*(Fintype.card I : ℝ)⁻¹ := by
  apply effective_time_link_entry_bound W (fun t=>W t-flatLinkMatrix) ts hL hδ _ hW hR _ hLen i j
  · intro t
    exact (sub_add_cancel (W t) flatLinkMatrix).symm
  · intro t v
    exact effective_vec_contraction_of_euclidean_op _ (hSpectral t) v

#print axioms effective_fixed_word_resolves_from_directed_spectrum
end
end JSP960.TrueFourCycle
