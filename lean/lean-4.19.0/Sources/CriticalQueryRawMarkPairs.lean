module

public import CriticalQueryOrderedChildRanks
@[expose] public section

/-! Translating the size-weighted multi-mark penalty into a sum of exact
ordered pair-hit probabilities. This counts same-child/other-child
pairs separately downstream without replacing a batch by independent bits. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A]

theorem mark_multi_debt_ordered_pairs (P : FiniteLaw Z) (M : Z→Finset A) :
    markMultiWeight (mapLaw P M) ≤
      ∑ ef ∈ (univ : Finset A).offDiag,probability P (fun z=>ef.1∈M z ∧ ef.2∈M z) := by
  classical
  have hStep (z : Z) :
      (if 2≤(M z).card then ((M z).card:ℝ) else 0) ≤
        ∑ ef ∈ (univ : Finset A).offDiag,if ef.1∈M z ∧ ef.2∈M z then (1:ℝ) else 0 := by
    rw [←sum_filter]
    have hS : ((univ : Finset A).offDiag.filter (fun ef=>ef.1∈M z ∧ ef.2∈M z))=(M z).offDiag := by
      ext ef
      simp only [mem_filter,mem_offDiag,mem_univ,true_and]
      tauto
    rw [hS,sum_const,nsmul_eq_mul,mul_one,offDiag_card]
    by_cases h : 2≤(M z).card
    · rw [ite_eq_left h]
      have hi : 1≤(M z).card-1 := by omega
      apply Nat.cast_le.mpr
      calc
        (M z).card=(M z).card*1 := (mul_one _).symm
        _≤(M z).card*((M z).card-1) := Nat.mul_le_mul_left _ hi
        _=_ := by rw [Nat.mul_sub_left_distrib,mul_one]
    · rw [ite_eq_right h]
      positivity
  have hMean : markMultiWeight (mapLaw P M)=
      pathMean (mapLaw P M) (fun H=>if 2≤H.card then (H.card:ℝ) else 0) := by
    unfold markMultiWeight pathMean
    exact sum_congr rfl (fun H _=>by
      by_cases h : 2≤H.card
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h,mul_zero])
  rw [hMean,pathMean_mapLaw]
  have H := sum_le_sum (s:=(univ : Finset Z)) (fun z _=>mul_le_mul_of_nonneg_left (hStep z) (P.nonneg z))
  unfold pathMean
  apply H.trans_eq
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ef _
  unfold probability
  apply sum_congr rfl
  intro z _
  by_cases h : ef.1∈M z ∧ ef.2∈M z
  · rw [ite_eq_left h,ite_eq_left h,mul_one]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

#print axioms mark_multi_debt_ordered_pairs
end
end JSP960.CriticalQuery.Predictable
