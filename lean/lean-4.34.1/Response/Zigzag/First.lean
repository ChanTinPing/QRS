module

public import Response.Zigzag.Mass
public import Response.Zigzag.Fall
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

theorem extend_mats (hn : 0 < n) (hb : 0 < b) (s : ℕ) :
    (s+1:ℝ) * annealed n b (s+1) ≤
      annealed n b s * expected n b * exp (-((s:ℝ)*b^2/n)) := by
  have h1 : ((mats n b (s+1)).card:ℝ) * (s+1:ℝ) ≤
      ((mats n b s).card:ℝ) * ((n-s*b).choose b:ℝ) := by exact_mod_cast mats_step n b s
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (choose_drop hn (s*b) b hb) (by positivity))
  rw [Nat.cast_mul,mul_assoc (s:ℝ),← sq] at h2
  unfold annealed expected
  rw [pow_succ]
  field_simp
  linarith

def packingCost (n b s : ℕ) : ℝ := (b:ℝ)^2 * (s:ℝ) * (s-1:ℝ) / (2*n)

theorem first_moment (hn : 0 < n) (hb : 0 < b) (s : ℕ) :
    (s.factorial:ℝ) * annealed n b s ≤ expected n b ^ s * exp (-packingCost n b s) := by
  induction s with
  | zero =>
    have h : mats n b 0 = {∅} := by ext; simp only [mem_mats,card_eq_zero,mem_singleton]; exact and_iff_left_of_imp (by rintro rfl; simp [apart])
    simp [annealed,h,packingCost]
  | succ s ih =>
    have h1 := mul_le_mul_of_nonneg_left (extend_mats hn hb s)
      (Nat.cast_nonneg (α := ℝ) (s.factorial))
    have hx : 0 ≤ expected n b := by unfold expected; positivity
    have h2 := mul_le_mul_of_nonneg_right ih (show 0 ≤ expected n b *
      exp (-((s:ℝ)*b^2/n)) by positivity)
    have he : -packingCost n b (s+1) = -packingCost n b s + -((s:ℝ)*b^2/n) := by
      unfold packingCost
      push_cast
      ring
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,he,exp_add,pow_succ]
    linarith

def slope (n b s : ℕ) :=
  log (expected n b) - log s + 1 - (b:ℝ) * ((s:ℝ)*b/n - b/n) / 2

theorem packing_bound (hn : 0 < n) (hb : 0 < b) (hbn : b ≤ n) {s : ℕ} (hs : 1 ≤ s) :
    fraction (accident n b s) ≤ exp (s * slope n b s) := by
  have he : 0 < expected n b := by
    have := Nat.choose_pos hbn
    unfold expected; positivity
  have hf : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
  apply (mats_prob n b s).trans
  apply le_of_mul_le_mul_left _ hf
  apply (first_moment hn hb s).trans
  nth_rw 1 [← exp_log he]
  rw [← exp_natCast_mul,← exp_add,← exp_log hf,← exp_add]
  apply exp_le_exp.mpr
  unfold packingCost slope
  simp only [div_eq_mul_inv,mul_inv_rev]
  linarith [(factorial_error hs).1]
end Response.Zigzag

