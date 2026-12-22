module

public import TrueFourCycleHigherOffSameDensityCellRate
public import TrueFourCycleHigherOffOriginalGoodPrefix
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.PrefixMixture
open MeasureTheory Set Finset JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open scoped BigOperators Classical
noncomputable section

theorem higher_off_accepted_paid_one_cell {H : Type*} {X : H→Type*}
    [∀ h,MeasurableSpace (X h)] (D : OutcomeLaw H)
    (clock : ∀ h,Measure (X h)) (A B : ∀ h,Set (X h))
    (keep : H→Bool) (q f : H→ℝ) (Q : ℝ) (ell : ℕ)
    (hQ : 0≤Q)
    (hQH : ∀ w∈D.outcomes,keep w=true→0≤q w ∧ q w≤Q)
    (hPoint : ∀ w∈D.outcomes,keep w=true→
      |f w|≤q w^ell*((clock w (A w)).toReal+(clock w (B w)).toReal)) :
    mean D (fun w=>if keep w then |f w| else 0) ≤
      Q^ell*(mixedClockMass D clock A+mixedClockMass D clock B) := by
  unfold mean mixedClockMass
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  rw [←mul_add,show ∀ x y : ℝ,Q^ell*(x*y)=x*(Q^ell*y) by intros; ring]
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg w hw)
  cases h : keep w
  · simp [h]
    positivity
  · change (if keep w = true then |f w| else 0) ≤ _
    rw [ite_eq_left h]
    have hh := hQH w hw h
    exact (hPoint w hw h).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1 hh.2 ell) (by positivity))

theorem higher_off_accepted_abs_roster_aggregate {H I C : Type*}
    [Fintype I] [Fintype C] (D : OutcomeLaw H) (keep : H→Bool)
    (f : H→I→C→ℝ) (total : H→ℝ) (budget : I→C→ℝ)
    (hTotal : ∀ h∈D.outcomes,keep h=true→ total h=∑ i,∑ c,f h i c)
    (hPaid : ∀ i c,mean D (fun h=>if keep h then |f h i c| else 0)≤budget i c) :
    mean D (fun h=>if keep h then |total h| else 0) ≤ ∑ i,∑ c,budget i c := by
  have hFirst : mean D (fun h=>if keep h then |total h| else 0) ≤
      mean D (fun h=>∑ i,∑ c,if keep h then |f h i c| else 0) := by
    unfold mean
    apply Finset.sum_le_sum
    intro w hw
    apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg w hw)
    cases h : keep w
    · simp [h]
    · simp only [h,ite_true,hTotal w hw h]
      apply (abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum (fun i _=>abs_sum_le_sum_abs _ _)
  have hEnv : mean D (fun h=>∑ i,∑ c,if keep h then |f h i c| else 0) =
      ∑ i,∑ c,mean D (fun h=>if keep h then |f h i c| else 0) := by
    unfold mean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
  exact hFirst.trans (hEnv.trans_le (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun c _=>hPaid i c))))

#print axioms higher_off_accepted_paid_one_cell
#print axioms higher_off_accepted_abs_roster_aggregate
end
end JSP960.TrueFourCycle
