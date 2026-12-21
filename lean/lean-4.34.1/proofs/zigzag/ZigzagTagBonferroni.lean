module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
@[expose] public section

/-! Weighted finite Bonferroni bounds and the split into repeated
neighbors and distinct triples in the ordered tag calculation. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω I : Type*}

def eventMass (sample : Finset Ω) (mass : Ω → ℝ) (event : Ω → Prop) : ℝ :=
  ∑ a ∈ sample, if event a then mass a else 0

private theorem point_bonferroni (T : Finset I) (holds : I → Prop) :
    (∑ i ∈ T, (if holds i then 1 else 0 : ℝ)) - (if ∃ i ∈ T, holds i then 1 else 0) ≤
      ∑ i ∈ T, ∑ j ∈ T.erase i, (if holds i ∧ holds j then 1 else 0 : ℝ) := by
  let active := T.filter holds
  have pair (i : I) (h : holds i) :
      ((T.erase i).filter fun j => holds i ∧ holds j) = active.erase i := by
    ext j
    simp only [active,mem_filter,mem_erase,h,true_and]
    tauto
  have count : (∑ i ∈ T, ∑ j ∈ T.erase i, (if holds i ∧ holds j then 1 else 0 : ℝ)) =
      (active.card:ℝ) * ((active.card-1:ℕ):ℝ) := by
    have split (i : I) (hi : i ∈ T) :
        (∑ j ∈ T.erase i, (if holds i ∧ holds j then 1 else 0 : ℝ)) =
        if holds i then ((active.card-1:ℕ):ℝ) else 0 := by
      by_cases h : holds i
      · rw [← sum_filter,pair i h,sum_const,nsmul_eq_mul,mul_one,ite_eq_left h]
        rw [card_erase_of_mem (mem_filter.mpr ⟨hi,h⟩)]
      · simp only [h,false_and,ite_false,sum_const_zero]
    rw [sum_congr rfl split, ← sum_filter, sum_const,nsmul_eq_mul]
  rw [count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases h : ∃ i ∈ T, holds i
  · rw [ite_eq_left h]
    obtain ⟨i,hi,hold⟩ := h
    have nonempty : 1 ≤ active.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hold⟩⟩
    change (active.card:ℝ)-1 ≤ active.card*((active.card-1:ℕ):ℝ)
    rw [Nat.cast_sub nonempty,Nat.cast_one]
    have h : (1:ℝ) ≤ active.card := by exact_mod_cast nonempty
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h)
  · rw [ite_eq_right h]
    change (active.card:ℝ) - 0 ≤ active.card*((active.card-1:ℕ):ℝ)
    have he : active = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact h ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    simp [he]

theorem eventMass_bonferroni (sample : Finset Ω) (mass : Ω → ℝ) (nn : ∀ a ∈ sample, 0 ≤ mass a)
    (T : Finset I) (events : I → Ω → Prop) :
    (∑ i ∈ T, eventMass sample mass (events i)) - eventMass sample mass (fun a => ∃ i ∈ T, events i a) ≤
      ∑ i ∈ T, ∑ j ∈ T.erase i, eventMass sample mass (fun a => events i a ∧ events j a) := by
  unfold eventMass
  let ind (p : Prop) : ℝ := if p then 1 else 0
  have indicator (p : Prop) (z : ℝ) : (if p then z else 0) = z*ind p := by unfold ind; split <;> simp_all
  simp_rw [indicator]
  rw [sum_comm,← sum_sub_distrib]
  have first (a : Ω) :
      (∑ i ∈ T, mass a*ind (events i a)) - mass a*ind (∃ i ∈ T, events i a) =
      mass a*((∑ i ∈ T, ind (events i a)) - ind (∃ i ∈ T, events i a)) := by
    rw [← mul_sum,mul_sub]
  simp_rw [first]
  have local_bound (a : Ω) :
      (∑ i ∈ T, ind (events i a)) - ind (∃ i ∈ T, events i a) ≤
        ∑ i ∈ T, ∑ j ∈ T.erase i, ind (events i a ∧ events j a) := by
    have eq : (∑ i ∈ T, ∑ j ∈ T.erase i, (if events i a ∧ events j a then 1 else 0 : ℝ)) =
        ∑ i ∈ T, ∑ j ∈ T.erase i, ind (events i a ∧ events j a) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : events i a ∧ events j a
      · simp only [ind,ite_eq_left h]
      · simp only [ind,ite_eq_right h]
    rw [← eq]
    by_cases h : ∃ i ∈ T, events i a
    · simpa only [ind,ite_eq_left h] using point_bonferroni T (fun i => events i a)
    · simpa only [ind,ite_eq_right h] using point_bonferroni T (fun i => events i a)
  refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (local_bound a) (nn a ha)).trans_eq ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem repeated_neighbors_le (T : Finset I) (p joint : I → ℝ) (triple : I → I → ℝ) (pmax : ℝ)
    (hp : ∀ i ∈ T, p i ≤ pmax) (hj : ∀ i ∈ T, 0 ≤ joint i)
    (htriple : ∀ i ∈ T, ∀ j ∈ T.erase i, p i*joint j ≤ triple i j) :
    (∑ i ∈ T, p i)*(∑ j ∈ T, joint j) ≤
      pmax*(∑ i ∈ T, joint i)+∑ i ∈ T, ∑ j ∈ T.erase i, triple i j := by
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum, ← sum_erase_add _ _ hi, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (hp i hi) (hj i hi)) (sum_le_sum fun j hj' => htriple i hi j hj')

end Response.Zigzag.Replica.FibreRepair
