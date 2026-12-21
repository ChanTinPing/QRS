module

public import FVTerminalScalar
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section

/-! # The single-edge jump for arbitrary odds

The odds identity also admits a spin frozen at either sign. We avoid
dividing by its mass and obtain both constants from the same jump bound.
-/

namespace FVRank
open FVTerminal Real
noncomputable section

variable {m : ℝ → ℝ} {a θ : ℝ}

theorem monotone (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (ht : 0 ≤ θ) :
    Monotone m := by
  intro x y h
  exact sub_nonneg.mp (loss_jump hm ho le_rfl zero_le_one (mul_nonneg ht (sub_nonneg.mpr h))).1

theorem tanh_exp (t : ℝ) :
    tanh t = (1 - exp (-(2*t))) / (1 + exp (-(2*t))) := by
  rw [tanh_eq, two_mul, neg_add, exp_add, exp_neg]
  field_simp

theorem tanh_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tanh t ∧ tanh t ≤ 1 - exp (-(2*t)) := by
  rw [tanh_exp]
  have h := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith : -(2*t) ≤ 0))
  exact ⟨div_nonneg h (by positivity), div_le_self h (by linarith [exp_pos (-(2*t))])⟩

theorem scale_jump (ha : 0 ≤ a) (ht : 0 ≤ θ) :
    min 1 θ * tanh a ≤ 1 - exp (-(2*(a*θ))) := by
  let t := min 1 θ
  have h0 : 0 ≤ t := le_min zero_le_one ht
  have h1 : t ≤ 1 := min_le_left _ _
  have hc := convexOn_exp.2 (Set.mem_univ (-(2*a))) (Set.mem_univ (0:ℝ)) h0
    (sub_nonneg.mpr h1) (by ring : t+(1-t)=1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at hc
  have he : exp (-(2*(a*θ))) ≤ exp (t * -(2*a)) := by
    rw [exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (show t ≤ θ from min_le_right _ _) ha]
  exact (mul_le_mul_of_nonneg_left (tanh_bounds ha).2 h0).trans (by linarith)

private theorem forward (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (ht : 0 ≤ θ)
    (ha : 0 ≤ a) {x y : ℝ} (h : a ≤ y-x) :
    (1 - exp (-(2*(a*θ)))) * gap m x ≤ 2*(m y - m x) ∧
    (1 - exp (-(2*(a*θ)))) * gap m y ≤ 2*(m y - m x) := by
  have hxy := monotone hm ho ht (show x ≤ y by linarith)
  have hx := sub_nonneg.mpr (abs_le.mp (hm x)).2
  have hy : 0 ≤ 1 + m y := by linarith [(abs_le.mp (hm y)).1]
  let P := (1 + m y)*(1 - m x)
  have hp : 0 ≤ P := mul_nonneg hy hx
  have he : exp (-(2*θ*(y-x))) * P = (1-m y)*(1+m x) := by
    unfold P
    rw [ho x y, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hr : 1-exp (-(2*(a*θ))) ≤ 1-exp (-(2*θ*(y-x))) :=
    sub_le_sub_left (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h ht])) _
  have hh : (1-exp (-(2*(a*θ)))) * P ≤ 2*(m y - m x) := by
    refine (mul_le_mul_of_nonneg_right hr hp).trans_eq ?_
    rw [sub_mul, one_mul, he]
    unfold P
    ring
  have hf : 0 ≤ 1-exp (-(2*(a*θ))) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  constructor
  · refine (mul_le_mul_of_nonneg_left ?_ hf).trans hh
    unfold gap P
    linarith [mul_le_mul_of_nonneg_right hxy hx]
  · refine (mul_le_mul_of_nonneg_left ?_ hf).trans hh
    unfold gap P
    linarith [mul_le_mul_of_nonneg_left hxy hy]

theorem jump_exp (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (ht : 0 ≤ θ)
    (ha : 0 ≤ a) {x y : ℝ} (h : a ≤ |y-x|) :
    (1 - exp (-(2*(a*θ)))) * gap m x ≤ 2*|m y - m x| := by
  rcases le_total x y with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (monotone hm ho ht hh))]
    exact (forward hm ho ht ha h).1
  · rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub] at h
    rw [abs_of_nonpos (sub_nonpos.mpr (monotone hm ho ht hh)),neg_sub]
    exact (forward hm ho ht ha h).2

theorem jump_tanh (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (ht : 0 ≤ θ)
    (ha : 0 ≤ a) {x y : ℝ} (h : a ≤ |y-x|) :
    1/2 * (1 - m x^2) * tanh (a*θ) ≤ |m y - m x| := by
  have hh := (mul_le_mul_of_nonneg_right (tanh_bounds (mul_nonneg ha ht)).2
    (gap_range hm x).1).trans (jump_exp hm ho ht ha h)
  unfold gap at hh
  linarith

theorem tanh_odds (b θ : ℝ) : Odds (fun x => tanh (b + θ*x)) θ := by
  have he (u : ℝ) : 1 + tanh u = exp (2*u) * (1 - tanh u) := by
    rw [tanh_exp,exp_neg]
    field_simp
    ring
  intro x y
  rw [he, he, show 2*(b + θ*y) = 2*θ*(y-x)+2*(b+θ*x) by ring,exp_add]
  ring

end
end FVRank
