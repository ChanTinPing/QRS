module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
@[expose] public section

/-! The exact linear and bilinear overlap of the two random vertex tag
fields in the high-side pair envelope. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type*}

theorem containing_card {V S : Finset X} {b : ℕ} (hS : S ⊆ V) (hb : S.card ≤ b) :
    ((V.powersetCard b).filter (fun U => S ⊆ U)).card = (V.card-S.card).choose (b-S.card) := by
  rw [← card_sdiff_of_subset hS, ← card_powersetCard]
  apply card_bij (fun U _ => U \ S)
  · intro U hU
    obtain ⟨hu,sub⟩ := mem_filter.mp hU
    obtain ⟨hu,card⟩ := mem_powersetCard.mp hu
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left S hu, by rw [card_sdiff_of_subset sub,card]⟩
  · intro U hU W hW h
    exact ((sdiff_union_of_subset (mem_filter.mp hU).2).symm.trans
      ((congrArg (fun T => T ∪ S) h).trans (sdiff_union_of_subset (mem_filter.mp hW).2)))
  · intro U hU
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hU
    have dis : Disjoint U S := disjoint_of_subset_left sub disjoint_sdiff_self_left
    refine ⟨U ∪ S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (sub.trans sdiff_subset) hS,?_⟩,
      subset_union_right⟩,?_⟩
    · rw [card_union_of_disjoint dis,card]
      omega
    · rw [union_sdiff_distrib,sdiff_eq_left.mpr dis,sdiff_self]
      simp

private theorem single_incidence {V : Finset X} {b : ℕ} (hb : 1 ≤ b) {a : X} (ha : a ∈ V) :
    ((V.powersetCard b).filter (fun U => a ∈ U)).card = (V.card-1).choose (b-1) := by
  have h := containing_card (b:=b) (singleton_subset_iff.mpr ha) (by rwa [card_singleton])
  simpa only [singleton_subset_iff,card_singleton] using h

private theorem pair_incidence {V : Finset X} {b : ℕ} (hb : 2 ≤ b) {a z : X}
    (ha : a ∈ V) (hz : z ∈ V) (ne : a ≠ z) :
    ((V.powersetCard b).filter (fun U => a ∈ U ∧ z ∈ U)).card = (V.card-2).choose (b-2) := by
  have pair : ({a,z}:Finset X) ⊆ V := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hz⟩
  have card : ({a,z}:Finset X).card = 2 := card_pair ne
  have h := containing_card (b:=b) pair (by rwa [card])
  simpa only [insert_subset_iff,singleton_subset_iff,card] using h

theorem tag_linear_sum (V : Finset X) {b : ℕ} (hb : 1 ≤ b) (w : X → ℝ) :
    (∑ U ∈ V.powersetCard b, ∑ v ∈ U, w v) = ((V.card-1).choose (b-1):ℝ) * ∑ v ∈ V, w v := by
  have expand (U : Finset X) (hU : U ∈ V.powersetCard b) :
      (∑ v ∈ U, w v) = ∑ v ∈ V, if v ∈ U then w v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp hU).1]
  rw [sum_congr rfl expand,sum_comm,mul_sum]
  exact sum_congr rfl fun v hv => by rw [← sum_filter,sum_const,nsmul_eq_mul,single_incidence hb hv]

theorem tag_bilinear_sum (V : Finset X) {b : ℕ} (hb : 2 ≤ b) (w z : X → ℝ) :
    (∑ U ∈ V.powersetCard b, (∑ v ∈ U, w v)*(∑ v ∈ U, z v)) =
      ((V.card-1).choose (b-1):ℝ) * (∑ v ∈ V, w v*z v) +
      ((V.card-2).choose (b-2):ℝ) * (∑ v ∈ V, ∑ y ∈ V.erase v, w v*z y) := by
  have expand (U : Finset X) (hU : U ∈ V.powersetCard b) :
      (∑ v ∈ U, w v)*(∑ v ∈ U, z v) =
        ∑ v ∈ V, ∑ y ∈ V, if v ∈ U ∧ y ∈ U then w v*z y else 0 := by
    have sub := (mem_powersetCard.mp hU).1
    rw [sum_mul]
    simp_rw [mul_sum]
    calc
      _ = ∑ v ∈ V, if v ∈ U then (∑ y ∈ U, w v*z y) else 0 := by
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
      _ = _ := by
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ U
        · simp only [hv,ite_true,true_and]
          rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
        · simp only [hv,ite_false,false_and,sum_const_zero]
  rw [sum_congr rfl expand, sum_comm]
  simp_rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_comm, ← sum_erase_add _ _ hv]
  simp_rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp only [and_self,single_incidence (show 1 ≤ b by omega) hv]
  rw [add_comm]
  refine congrArg (fun q => ((V.card-1).choose (b-1):ℝ)*(w v*z v)+q) (sum_congr rfl fun y hy => ?_)
  exact congrArg (fun m : ℕ => (m:ℝ)*(w v*z y))
    (pair_incidence hb hv (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)

theorem tag_overlap_sum (V : Finset X) {b : ℕ} (hb : 2 ≤ b) (w z : X → ℝ) :
    (∑ U ∈ V.powersetCard b, (1+∑ v ∈ U, w v)*(1+∑ v ∈ U, z v)) =
      (V.card.choose b:ℝ) + ((V.card-1).choose (b-1):ℝ) * (∑ v ∈ V, (w v+z v+w v*z v)) +
      ((V.card-2).choose (b-2):ℝ) * (∑ v ∈ V, ∑ y ∈ V.erase v, w v*z y) := by
  simp only [add_mul,mul_add,one_mul,mul_one,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,
    card_powersetCard,tag_linear_sum V (show 1 ≤ b by omega),tag_bilinear_sum V hb]
  ring

private theorem choose_incident_one {n b : ℕ} (hb : 1 ≤ b) :
    n.choose b * b = n * (n-1).choose (b-1) := by
  simpa only [Nat.choose_one_right] using (Nat.choose_mul (n:=n) hb)

private theorem choose_incident_two {n b : ℕ} (hb : 2 ≤ b) :
    n.choose b * b * (b-1) = n*(n-1)*(n-2).choose (b-2) := by
  rw [choose_incident_one (by omega : 1 ≤ b),mul_assoc,choose_incident_one (by omega : 1 ≤ b-1)]
  rw [Nat.sub_sub,Nat.sub_sub,←mul_assoc]

/-- Equation (7) of the high-side pair envelope after normalizing the
sum over labels. The last line has the off-diagonal vertex pairs only. -/
theorem tag_overlap_normalized (V : Finset X) {b : ℕ} (hb : 2 ≤ b) (hm : b ≤ V.card)
    (S : ℝ) (w z : X → ℝ) :
    (S/(V.card.choose b:ℝ)) * (∑ U ∈ V.powersetCard b, (1+∑ v ∈ U, w v)*(1+∑ v ∈ U, z v)) =
      S + (S*b/V.card) * (∑ v ∈ V, (w v+z v+w v*z v)) +
        (S*b*((b:ℝ)-1)/(V.card*((V.card:ℝ)-1))) *
          ((∑ v ∈ V, w v)*(∑ v ∈ V, z v)-∑ v ∈ V, w v*z v) := by
  let c := (V.card.choose b:ℝ)
  let x := (V.card:ℝ)
  have hc : 0 < c := by unfold c; exact_mod_cast Nat.choose_pos hm
  have hx : 0 < x := by unfold x; exact_mod_cast (show 0 < V.card by omega)
  have hx' : 0 < x-1 := by unfold x; exact sub_pos.mpr (by exact_mod_cast (show 1 < V.card by omega))
  have ratio₁ : ((V.card-1).choose (b-1):ℝ)/c = b/x := by
    have h := congrArg (fun m : ℕ => (m:ℝ)) (choose_incident_one (n:=V.card) (b:=b) (by omega))
    push_cast at h
    change c*(b:ℝ) = x*((V.card-1).choose (b-1):ℝ) at h
    field_simp [hc.ne',hx.ne']
    linear_combination -h
  have ratio₂ : ((V.card-2).choose (b-2):ℝ)/c = (b:ℝ)*((b:ℝ)-1)/(x*(x-1)) := by
    have h := congrArg (fun m : ℕ => (m:ℝ)) (choose_incident_two (n:=V.card) (b:=b) hb)
    push_cast at h
    rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_sub (by omega : 1 ≤ V.card),Nat.cast_one] at h
    change c*(b:ℝ)*((b:ℝ)-1) = x*(x-1)*((V.card-2).choose (b-2):ℝ) at h
    field_simp [hc.ne',hx.ne',hx'.ne']
    linear_combination -h
  have off : (∑ v ∈ V, ∑ y ∈ V.erase v, w v*z y) =
      (∑ v ∈ V, w v)*(∑ v ∈ V, z v)-∑ v ∈ V, w v*z v := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_erase_add _ _ hv,mul_add,mul_sum,add_sub_cancel_right]
  rw [tag_overlap_sum V hb, off]
  calc
    _ = S * (c/c) + S * (((V.card-1).choose (b-1):ℝ)/c) * (∑ v ∈ V, (w v+z v+w v*z v)) +
        S * (((V.card-2).choose (b-2):ℝ)/c) *
          ((∑ v ∈ V, w v)*(∑ v ∈ V, z v)-∑ v ∈ V, w v*z v) := by unfold c; ring
    _ = _ := by rw [div_self hc.ne',mul_one,ratio₁,ratio₂]; unfold x; ring

end Response.Zigzag.Replica.FibreRepair
