module

public import TrueFourCycleEffectivePhysicalWeightedLink
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] in
theorem effective_flat_matrix_idempotent :
    (flatLinkMatrix : Matrix I I ℝ)*flatLinkMatrix = flatLinkMatrix := by
  ext i j
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Matrix.mul_apply,flatLinkMatrix,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

abbrev effectiveFlatProjection : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  effectiveMatrixCLM (I:=I) flatLinkMatrix

theorem effective_flat_projection_idempotent :
    (effectiveFlatProjection : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)*
      effectiveFlatProjection = effectiveFlatProjection := by
  rw [←map_mul,effective_flat_matrix_idempotent]

omit [Nonempty I] in
theorem effective_flat_projection_coord (x : EuclideanSpace ℝ I) (i : I) :
    effectiveFlatProjection x i = (Fintype.card I : ℝ)⁻¹ * ∑ j,x j := by
  rw [JSP960.BookPrivateCavity.eucOperator_expand]
  simp only [effectiveFlatProjection,effective_euclidean_matrix_entry,flatLinkMatrix,Finset.mul_sum]

omit [Nonempty I] in
theorem effective_flat_projection_inner_nonnegative (x : EuclideanSpace ℝ I) :
    (0:ℝ) ≤ inner ℝ x (effectiveFlatProjection x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change 0≤∑ j, effectiveFlatProjection x j * star (x j)
  simp only [star_trivial]
  simp_rw [effective_flat_projection_coord x]
  rw [←Finset.mul_sum]
  nlinarith only [mul_nonneg (inv_nonneg.mpr (by positivity : (0:ℝ)≤Fintype.card I))
    (sq_nonneg (∑ j,x j))]

#print axioms effective_flat_projection_idempotent
#print axioms effective_flat_projection_inner_nonnegative
end
end JSP960.TrueFourCycle
