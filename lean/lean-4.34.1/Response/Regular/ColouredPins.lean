module

public import Response.Regular.Coloured
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Coloured

variable {W A Ω : Type} [DecidableEq W] {U : Finset W} {t : Finset Ω} {r : Ω → W → W}
    {c : W → A} (D : Coloured c U t r)

include D in
theorem pin_sum {i : W} (hi : i ∈ U) (s : Finset Ω) (sub : s ⊆ t) :
    (∑ j ∈ U.erase i, ((pinned s r i j).card:ℝ)) = s.card := by
  have e : (∑ j ∈ U.erase i, (pinned s r i j).card) = s.card := by
    simp only [pinned,card_filter]
    rw [sum_comm]
    have a (ω) (hw : ω ∈ s) :
        (∑ j ∈ U.erase i, if r ω i = j then (1:ℕ) else 0) = 1 := by
      simp [D.stays ω (sub hw) i hi,D.free ω (sub hw) i hi]
    rw [sum_congr rfl a]
    simp
  exact_mod_cast e

def floor (c : W → A) (U : Finset W) (M : ℝ) :=
  ∀ j ∈ U, M ≤ ((U.filter fun b => c j = c b).card:ℝ)

theorem lower_filter {M : ℝ} (f : floor c U M) (i : W) :
    floor c (U.erase i) (M-1) := by
  intro j hj
  have m := f j (mem_of_mem_erase hj)
  have e := card_erase_eq_ite (s:=U.filter fun b => c j = c b) (a:=i)
  rw [filter_erase]
  have z : ((U.filter fun b => c j = c b).card:ℝ) ≤
      (((U.filter fun b => c j = c b).erase i).card:ℝ)+1 := by
    exact_mod_cast (show (U.filter fun b => c j = c b).card ≤
      ((U.filter fun b => c j = c b).erase i).card+1 by rw [e]; split <;> omega)
  linarith

include D in
theorem uniform {M : ℝ} (f : floor c U M) {i j : W} (hi : i ∈ U) (hj : j ∈ U.erase i) :
    (M-1) * (pinned t r i j).card ≤ (t.card:ℝ) := by
  let s := (U.erase i).filter fun b => c j = c b
  have t1 (b) (hb : b ∈ s) : ((pinned t r i j).card:ℝ) = (pinned t r i b).card := by
    rw [D.equal hj (mem_filter.mp hb).1 (mem_filter.mp hb).2]
  refine (mul_le_mul_of_nonneg_right (lower_filter f i j hj) (Nat.cast_nonneg _)).trans ?_
  rw [← nsmul_eq_mul,← sum_const,sum_congr rfl t1]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    Nat.cast_nonneg _)).trans_eq (D.pin_sum hi t Subset.rfl)

end Response.Regular.Coloured
