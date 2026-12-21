module

public import Response.Regular.PivotHard
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

theorem soft_pivot (size : 3 ≤ Fintype.card C) (b : Option C) :
    let w : Fin (n+1) → Option C := Fin.cons b (fun _ => none)
    1 ≤ (absent (hardSet C) w).card ∧ ∀ i, signal (without w i) = none := by
  intro w
  have eq : absent (hardSet C) w = (hardSet C).erase b := by
    unfold w
    rw [absent_head]
    ext a
    cases a <;> simp [absent,hardSet]
  have z : 2 ≤ (absent (hardSet C) w).card := by
    rw [eq]
    by_cases h : b ∈ hardSet C
    · rw [card_erase_of_mem h,hard_card]; omega
    · rw [erase_eq_of_notMem h,hard_card]; omega
  have hv : 1 ≤ (absent (hardSet C) w).card := by omega
  refine ⟨hv,fun i => (signal_spec _ (valid_without w i hv) none).mpr ?_⟩
  rw [unmarked w i] at z
  exact z.trans (card_le_card (erase_subset _ _))

theorem prepare (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n)
    (a : Option C) :
    ∃ x : Fin n → Option C, (a = none → x = fun _ => none) ∧
      ∀ b, allowed a b →
        let w : Fin (n+1) → Option C := Fin.cons b x
        1 ≤ (absent (hardSet C) w).card ∧ ∀ i, signal (without w i) = a := by
  cases a with
  | none => exact ⟨fun _ => none,fun _ => rfl,fun b _ => soft_pivot size b⟩
  | some a =>
    obtain ⟨x,t,h⟩ := hard_word room a
    exact ⟨x,by simp,hard_pivot a t h⟩

end Response.Regular.Pivot
