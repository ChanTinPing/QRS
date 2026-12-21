module

public import ZigzagRepairNextDistance
@[expose] public section

/-! Elementary symmetric polynomials bounded by powers of the first
sum. The argument applies both to selecting the blocks of a matching
and to selecting the vertices of each block. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {α : Type} [DecidableEq α]

def elem (Y : Finset α) (w : α → ℝ) (j : ℕ) :=
  ∑ T ∈ Y.powersetCard j, ∏ A ∈ T, w A

theorem elem_step (Y : Finset α) (w : α → ℝ) (j : ℕ) (hw : ∀ A, 0 ≤ w A) :
    (j+1:ℝ) * elem Y w (j+1) ≤ elem Y w j * (∑ A ∈ Y, w A) := by
  let L := (Y.powersetCard (j+1)).sigma (fun T => T)
  let R := (Y.powersetCard j).sigma (fun T => Y \ T)
  have l : (j+1:ℝ) * elem Y w (j+1) = ∑ p ∈ L, ∏ A ∈ p.1, w A := by
    rw [elem,mul_sum]
    unfold L
    rw [sum_sigma]
    refine sum_congr rfl fun T ht => ?_
    dsimp only
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2,Nat.cast_add,Nat.cast_one]
  have r : (∑ p ∈ R, (∏ A ∈ p.1, w A) * w p.2) ≤ elem Y w j * (∑ A ∈ Y, w A) := by
    unfold R elem
    rw [sum_sigma,sum_mul]
    refine sum_le_sum fun T _ => ?_
    dsimp only
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun A _ _ => hw A)) (prod_nonneg fun A _ => hw A)
  rw [l]
  refine le_trans (le_of_eq ?_) r
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩) (fun p _ => ⟨insert p.2 p.1,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,A⟩ hp
    obtain ⟨t,a⟩ := mem_sigma.mp hp
    obtain ⟨s,e⟩ := mem_powersetCard.mp t
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans s,
      by rw [card_erase_of_mem a,e,Nat.add_sub_cancel]⟩,mem_sdiff.mpr ⟨s a,notMem_erase _ _⟩⟩
  · rintro ⟨T,A⟩ hp
    obtain ⟨t,a⟩ := mem_sigma.mp hp
    obtain ⟨s,e⟩ := mem_powersetCard.mp t
    obtain ⟨y,o⟩ := mem_sdiff.mp a
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset y s,by rw [card_insert_of_notMem o,e]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨T,A⟩ hp
    have ha : A ∈ T := (mem_sigma.mp hp).2
    simp only [insert_erase ha]
  · rintro ⟨T,A⟩ hp
    have ha : A ∉ T := (mem_sdiff.mp (mem_sigma.mp hp).2).2
    simp only [erase_insert ha]
  · rintro ⟨T,A⟩ hp
    have ha : A ∈ T := (mem_sigma.mp hp).2
    exact (prod_erase_mul _ _ ha).symm

theorem elem_bound (Y : Finset α) (w : α → ℝ) (j : ℕ) (hw : ∀ A, 0 ≤ w A) :
    j.factorial * elem Y w j ≤ (∑ A ∈ Y, w A)^j := by
  induction j with
  | zero => simp [elem]
  | succ j ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm _ (j.factorial:ℝ),
      mul_assoc,pow_succ]
    refine (mul_le_mul_of_nonneg_left (elem_step Y w j hw) (by positivity :
      (0:ℝ) ≤ j.factorial)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => hw _)

#print axioms elem_bound
end Distance

end Response.Zigzag.Replica.FibreRepair
