module

public import TerminalEdgeMassNativePrefixHilbertConvolution
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset MeasureTheory intervalIntegral NormedSpace
open JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_convolution_remove_semigroup_frobenius {α τ : Type*} [Fintype α]
    (T : Finset τ) (A : EucOp α) (S B C : ℝ) (hS : 0≤S) (hB : 0≤B)
    (F : τ→ℝ→EuclideanSpace ℝ α) (hF : ∀ τ∈T,Continuous (F τ))
    (hOp : ∀ t∈Set.Icc 0 S,‖exp ((-t) • A)‖≤B)
    (hFA : ∀ t∈Set.Icc 0 S,(∑ j∈T,‖A (F j t)‖^2)≤C) :
    (∑ j∈T,‖degreeGateLinearConvolution (-A) (F j) S-(∫ t in (0:ℝ)..S,F j t)‖^2)≤
      S^4*B^2*C := by
  let +nondep : NormedAlgebra ℚ (EucOp α) := NormedAlgebra.restrictScalars ℚ ℝ _
  let U (t : ℝ) := exp ((-(S-t)) • A)
  let D (j : τ) (t : ℝ) := U t (F j t)-F j t
  have hC : Continuous U :=
    exp_continuous.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)
  have hD (j : τ) (hj : j∈T) : Continuous (D j) :=
    (hC.clm_apply (hF j hj)).sub (hF j hj)
  have hEq (j : τ) (hj : j∈T) :
      degreeGateLinearConvolution (-A) (F j) S-(∫ t in (0:ℝ)..S,F j t)=
          ∫ t in (0:ℝ)..S,D j t := by
    unfold degreeGateLinearConvolution
    simp only [smul_neg,←neg_smul]
    rw [←intervalIntegral.integral_sub
      ((hC.clm_apply (hF j hj)).intervalIntegrable _ _)
      ((hF j hj).intervalIntegrable _ _)]
  have hActual (t : ℝ) (ht : t∈Set.Icc 0 S) : (∑ j∈T,‖D j t‖^2)≤(B*S)^2*C := by
    have hT : S-t∈Set.Icc 0 S := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hCol (j : τ) : ‖D j t‖^2≤(B*S)^2*‖A (F j t)‖^2 := by
      have hP := degree_gate_signed_exp_increment A (S-t) B (F j t) hT.1 hB (fun x hx=>hOp x ⟨hx.1,hx.2.trans hT.2⟩)
      have H := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT.2 hB) (norm_nonneg (A (F j t))))
      exact (pow_le_pow_left₀ (norm_nonneg _) (hP.trans H) 2).trans_eq (mul_pow _ _ 2)
    exact ((sum_le_sum (fun j _=>hCol j)).trans_eq (by rw [←mul_sum])).trans
      (mul_le_mul_of_nonneg_left (hFA t ht) (sq_nonneg _))
  rw [sum_congr rfl (fun j hj=>congrArg (fun x=>‖x‖^2) (hEq j hj))]
  exact (degree_gate_hilbert_integral_family T S _ hS D hD hActual).trans_eq (by ring)

#print axioms degree_gate_convolution_remove_semigroup_frobenius
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
