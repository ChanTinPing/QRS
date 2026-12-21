module

public import TrueFourCycleEffectiveMixedPositiveEvolution
public import TrueFourCycleEffectiveMixedPositiveOuter
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_growth_tail_occupied_left
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ)
    {p a b d Q : ℝ} (hp : 0≤p) (ha : 0≤a) (hab : a≤b) (hd : 0≤d)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p)
    (hFlat : ∀ ts : List ℝ,ts.length=k+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (M H : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hQ : ∀ j,columnAbs H j≤Q) :
    effectiveOccupiedAbs M ((effectiveArmTotal F false a b-effectiveArmHead F false (k+1) a b)*H) ≤
      (∑ i,∑ j,M i j)*d*(((b-a)^(k+1)/((k+1).factorial:ℝ))*Real.exp (p*(b-a)))*Q := by
  have hNorm (t) : ‖F t‖≤p :=
    signed_operator_absolute_row_column _ hp (hFrow t).1 (hFrow t).2
  rw [effective_arm_total_sub_head]
  unfold effectiveOccupiedAbs
  simpa only [mul_assoc] using effective_signed_prefix_with_right_factor F hF hp hNorm k ha hab le_rfl hd
    (Real.exp_nonneg _) M H hM hFlat
    (fun t ht j=>((effective_dyson_absolute_evolution_marginals F hF ht.1 hp hFrow).2 j).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hp))) hQ

theorem effective_growth_head_marginals_left
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ)
    {p a b : ℝ} (hp : 0≤p) (hab : a≤b)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p) :
    let X := effectiveArmHead F false k a b
    (∀ i,rowAbs X i≤Real.exp (p*(b-a))) ∧
    ∀ j,columnAbs X j≤Real.exp (p*(b-a)) := by
  have hM := effective_left_head_two_marginals F hF k hab hp hFrow
  have hB : effectiveHeadBudget p a b k≤Real.exp (p*(b-a)) :=
    Real.sum_le_exp_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hab)) k
  exact ⟨fun i=>(hM.1 i).trans hB,fun j=>(hM.2 j).trans hB⟩

theorem effective_growth_tail_occupied_transposed
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ)
    {p a b d Q : ℝ} (hp : 0≤p) (ha : 0≤a) (hab : a≤b) (hd : 0≤d)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p)
    (hFlat : ∀ ts : List ℝ,ts.length=k+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (M H : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hSym : ∀ i j,M i j=M j i)
    (hQ : ∀ j,rowAbs H j≤Q) :
    effectiveOccupiedAbs M (H*((effectiveArmTotal F false a b)ᵀ-(effectiveArmHead F false (k+1) a b)ᵀ)) ≤
      (∑ i,∑ j,M i j)*d*(((b-a)^(k+1)/((k+1).factorial:ℝ))*Real.exp (p*(b-a)))*Q := by
  rw [←Matrix.transpose_sub,←Matrix.transpose_transpose H,←Matrix.transpose_mul,
    effective_occupied_abs_transpose _ _ hSym]
  exact effective_growth_tail_occupied_left F hF k hp ha hab hd hFrow hFlat M Hᵀ hM hQ

#print axioms effective_growth_tail_occupied_transposed
end
end JSP960.TrueFourCycle

