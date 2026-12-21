module

public import TrueFourCycleLongInjectiveRelativeFlatBlock
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section

/-- A reference row of size one, rather than a coarse bounded row, is
what relates repeated steps at length O(log n) to the sharp forecast. -/
theorem longInjective_flat_projector_errors {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (K : Matrix I I ℝ) (ε : ℝ)
    (hRow : ∀ i, |(∑ j,K i j)-1|≤ε)
    (hCol : ∀ j, |(∑ i,K i j)-1|≤ε) :
    let P : Matrix I I ℝ := flatLinkMatrix
    let c := (Fintype.card I:ℝ)⁻¹
    (∀ i j, |(K*P-P) i j|≤ε*c) ∧ (∀ i j, |(P*(K-P)) i j|≤ε*c) := by
  intro P c
  have hCard : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : 0≤c := by positivity
  constructor
  · intro i j
    have H : (K*P-P) i j=((∑ v,K i v)-1)*c := by
      simp only [Matrix.sub_apply,Matrix.mul_apply,P,flatLinkMatrix,←Finset.sum_mul]
      change (∑ v,K i v)*c-c=((∑ v,K i v)-1)*c
      ring
    rw [H,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hRow i) hc
  · intro i j
    have H : (P*(K-P)) i j=c*((∑ v,K v j)-1) := by
      simp only [Matrix.mul_apply,Matrix.sub_apply,P,flatLinkMatrix,←Finset.mul_sum,
        Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      change c*((∑ v,K v j)-(Fintype.card I:ℝ)*c)=_
      have hh : (Fintype.card I:ℝ)*c=1 := mul_inv_cancel₀ hCard
      rw [hh]
    rw [H,abs_mul,abs_of_nonneg hc,mul_comm]
    exact mul_le_mul_of_nonneg_right (hCol j) hc

end
end JSP960.TrueFourCycle
