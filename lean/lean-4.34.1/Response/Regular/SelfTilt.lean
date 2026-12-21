module

public import Response.Regular.SelfClass
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W Ω : Type} [DecidableEq W] {U : Finset W} {t : Finset Ω} {r : Ω → W → W}

theorem point (D : SelfClass U t r) {F : Ω → ℝ} {c : ℝ} (h : D.Growth F c)
    {i b : W} (hi : i ∈ U) (hb : b ∈ U.erase i) :
    ((U.card:ℝ)-1) * (∑ ω ∈ t, if r ω i = b then F ω else 0) ≤
      ∑ ω ∈ t, (F ω+c) := by
  have e := sum_le_sum (s:=U.erase i) (fun a ha => D.step h ha hb)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
    Nat.cast_one,sum_comm] at e
  refine e.trans_eq (sum_congr rfl fun ω hw => ?_)
  simp [D.stays ω hw i hi,D.free ω hw i hi]

theorem row (D : SelfClass U t r) {F : Ω → ℝ} {c : ℝ} (h : D.Growth F c)
    (f : W → W → ℝ) (nn : ∀ i j, 0 ≤ f i j) {i : W} (hi : i ∈ U) :
    ((U.card:ℝ)-1) * (∑ ω ∈ t, f i (r ω i) * F ω) ≤
      (∑ b ∈ U.erase i, f i b) * ∑ ω ∈ t, (F ω+c) := by
  have e := sum_le_sum (s:=U.erase i) (fun b hb =>
    mul_le_mul_of_nonneg_left (D.point h hi hb) (nn i b))
  rw [← sum_mul] at e
  refine le_trans (le_of_eq ?_) e
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=U.erase i)]
  refine sum_congr rfl fun ω hw => ?_
  simp [D.stays ω hw i hi,D.free ω hw i hi,mul_left_comm]

theorem tilt (D : SelfClass U t r) (size : 1 < U.card)
    {F : Ω → ℝ} {c : ℝ} (h : D.Growth F c)
    (f : W → W → ℝ) (nn : ∀ i j, 0 ≤ f i j) :
    (∑ ω ∈ t, score U f (r ω) * F ω) ≤ target U f * ∑ ω ∈ t, (F ω+c) := by
  have p : 0 < (U.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast size)
  rw [target,div_mul_eq_mul_div,le_div_iff₀ p,mul_comm _ ((U.card:ℝ)-1)]
  have e := sum_le_sum (s:=U) (fun i hi => D.row h f nn hi)
  rw [← sum_mul,← mul_sum,sum_comm] at e
  simpa only [score,sum_mul] using e

end Response.Regular.SelfClass
