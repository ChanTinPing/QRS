module

public import SATTaggedPhysical
@[expose] public section

/-! A derivative-free envelope for the tagged intensity ratio. Reflecting
the integral defining Ψ separates the price of the two coordinates. -/
noncomputable section
namespace Response.SATSign.Tagged
open Real Set

theorem psi_reflect (a : ℝ) : highBluePsi (-a) = exp a * highBluePsi a := by
  by_cases h : a = 0
  · simp [h]
  simp only [highBluePsi,ite_eq_right (neg_ne_zero.mpr h),ite_eq_right h,neg_neg,exp_neg]
  field_simp
  ring

theorem ratio_reflect (a t : ℝ) : ratio a t = highBluePsi (a-t)/highBluePsi (-a) := by
  rw [ratio,psi_reflect,exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem ratio_bounds {a A t T x y : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc a A)
    (hy : y ∈ Icc t T) (hyx : y ≤ x) :
    ratio A t ≤ ratio x y ∧ ratio x y ≤ ratio a (min T a) := by
  simp only [ratio_reflect]
  have hp : 0 < highBluePsi (-x) := psi_pos (by linarith only [hx.1,ha])
  have hq : 0 < highBluePsi (-a) := psi_pos (by linarith only [ha])
  refine ⟨div_le_div₀ (highBluePsi_nonneg _) (highBluePsi_antitone (sub_le_sub hx.2 hy.1)) hp
    (highBluePsi_antitone (neg_le_neg hx.2)),
    div_le_div₀ (highBluePsi_nonneg _) (highBluePsi_antitone ?_) hq
    (highBluePsi_antitone (neg_le_neg hx.1))⟩
  rcases le_total T a with ht|ht
  · rw [min_eq_left ht]
    exact sub_le_sub hx.1 hy.2
  · rw [min_eq_right ht,sub_self]
    exact sub_nonneg.mpr hyx

theorem ratio_square {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    firstGap x y ^ 2 ≤ secondGap x y := by
  have h : ratio x y ≤ exp (y-x) := by
    rw [ratio_reflect,div_le_iff₀ (psi_pos (by linarith only [hx] : -x ≤ 1))]
    have h₁ := highBluePsi_antitone (by linarith only [hy] : -x ≤ -(x-y))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_nonneg (y-x))
    rw [psi_reflect (x-y),← mul_assoc,← exp_add,show y-x+(x-y)=0 by ring,exp_zero,one_mul] at h₂
    exact h₂
  have h₀ : 0 ≤ ratio x y :=
    div_nonneg (mul_nonneg (exp_nonneg _) (highBluePsi_nonneg _)) (highBluePsi_nonneg _)
  unfold firstGap secondGap
  linarith only [mul_le_mul_of_nonneg_left h h₀]

#print axioms ratio_bounds
#print axioms ratio_square
end Response.SATSign.Tagged