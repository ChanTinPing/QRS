module

public import Response.Observation.Walk
@[expose] public section
open Finset Response.ER Real
noncomputable section
namespace Response.Observation
variable {A : Type} [Fintype A] [DecidableEq A]
variable (p : Probe.Law A)

theorem walk_square (n : ℕ) (F : (A → ℕ) → ℝ) :
    (walk p n F)^2 ≤ walk p n (fun v => F v ^ 2) := by
  have h := walk_mono p n (F := fun v => 2 * walk p n F * F v)
    (G := fun v => F v^2 + walk p n F ^ 2)
    (fun v => by nlinarith [sq_nonneg (F v - walk p n F)])
  rw [times,plus,constant] at h
  nlinarith

theorem translation (n : ℕ) (a : A) (ha : 0 < p.w a)
    (F : (A → ℕ) → ℝ) {D : ℝ} (hF : ∀ v, |F v| ≤ D) :
    |walk p n (fun v => F (v + unit a)) - walk p (n+1) F| ≤
      D / √(((n:ℝ)+1)*p.w a) := by
  let m := ((n:ℝ)+1)*p.w a
  have hm : 0 < m := by unfold m; positivity
  have hd : 0 ≤ D := (abs_nonneg _).trans (hF 0)
  let G (v : A → ℕ) := ((v a:ℝ) - m)*F v
  have h : (walk p (n+1) G)^2 ≤ m*D^2 := by
    refine (walk_square _ _ _).trans ?_
    apply le_trans (b := walk p (n+1) (fun v => D^2 * ((v a:ℝ)-m)^2))
    · apply walk_mono
      intro v
      unfold G
      rw [mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hF v).trans (le_abs_self _))) (sq_nonneg _)
    rw [times]
    have he := bin_variance p (n+1) a
    rw [Nat.cast_succ] at he
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hm.le (sub_le_self _ (p.nonneg a))) (sq_nonneg _)
  have he : walk p (n+1) G =
      m * (walk p n (fun v => F (v + unit a)) - walk p (n+1) F) := by
    simp only [G,sub_mul,minus,times,pointed]
    unfold m
    ring
  rw [he,mul_pow] at h
  apply le_of_sq_le_sq _ (div_nonneg hd (sqrt_nonneg _))
  rw [sq_abs,div_pow,sq_sqrt hm.le]
  rw [le_div_iff₀ hm]
  apply le_of_mul_le_mul_left _ hm
  convert h using 1
  ring
end Response.Observation
