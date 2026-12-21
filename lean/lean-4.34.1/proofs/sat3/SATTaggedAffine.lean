module

public import SATTaggedPhysical
@[expose] public section

/-! Before packing finite coefficients, prove the price for the affine
substitution at the level of every nonnegative moment. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Real Set Finset
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

def shadow (Γ : ChannelLaw) (u : ℝ) (n : ℕ) :=
  ∫ x : Input, rate*x.2.val*(1-x.2.val)*(1-x.2.val+x.2.val*u)^n ∂(pair Γ).toMeasure

theorem shadow_zero (Γ : ChannelLaw) (n : ℕ) :
    shadow Γ 0 n = r Γ (n+1) := by
  unfold shadow r highBlueR pair
  simp only [mul_zero,add_zero,pow_zero,mul_one]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [pow_succ]
  ring

def blend (u s z : ℝ) (n : ℕ) := (1-s)*(1-z)^n+s*(1-z+z*u)^n

theorem blend_bounds {u s z : ℝ} (hu : 0 ≤ u) (hs : s ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ blend u s z n ∧ 0 ≤ (1-z+z*u)^n-(1-z)^n := by
  have hn : 0 ≤ 1-z := sub_nonneg.2 hz.2
  have hz' := mul_nonneg hz.1 hu
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (pow_nonneg hn _))
    (mul_nonneg hs.1 (pow_nonneg (add_nonneg hn hz') _)),
    sub_nonneg.2 (pow_le_pow_left₀ hn (le_add_of_nonneg_right hz') _)⟩

set_option maxHeartbeats 1500000 in
theorem shadow_le {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) {u s b : ℝ} (hu : 0 < u) (hs : s ∈ Icc (0:ℝ) 1)
    (hb : b ≤ highBluePsi (r Γ 1))
    (h₁ : u*s ≤ firstGap (r Γ 1) (r Γ 2))
    (h₂ : u*firstGap (r Γ 1) (r Γ 2) ≤ secondGap (r Γ 1) (r Γ 2)) (n : ℕ) :
    b*((1-s)*r Γ (n+1)+s*shadow Γ u n) ≤ rowP Γ (n+1) := by
  let I := sec (w Γ)
  obtain ⟨hz,he,hh,hv⟩ := physical hc hm
  have h1 : u*diff 1 I 1 0 ≤ diff 1 I 2 0 := by
    simp only [I,diff,one_mul,zero_add]
    linarith only [hv,mul_le_mul_of_nonneg_left h₂ hz.le,congrArg (u*·) hh]
  have h2 : I 0*s ≤ diff 1 I 1 0 / u := by
    rw [le_div_iff₀ hu]
    simp only [I,diff,one_mul,zero_add]
    linarith only [mul_le_mul_of_nonneg_left h₁ hz.le, hh]
  have h3 : b*exp (w Γ 0) ≤ I 0 := by
    rw [show I 0 = exp (w Γ 0) * highBluePsi (r Γ 1) from he,mul_comm b]
    exact mul_le_mul_of_nonneg_left hb (exp_nonneg _)
  apply le_of_mul_le_mul_right _ (exp_pos (w Γ 0))
  rw [p_diff,full_eq rate_pos.le,zero_add]
  simp only [pow_one]
  refine le_trans ?_ (warning_lower rate_pos.le (pair Γ) hu h1 n)
  rw [← shadow_zero,shadow,shadow,← integral_const_mul,← integral_const_mul,
    ← integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop)),
    ← integral_const_mul,← integral_mul_const]
  refine integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop)) ?_
  intro x
  simp only [mul_zero,add_zero]
  have hx := mul_nonneg (mul_nonneg rate_pos.le x.2.property.1) (sub_nonneg.mpr x.2.property.2)
  have B := blend_bounds hu.le hs x.2.property n
  have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 B.1) hx
  have G := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 B.2) hx
  unfold blend at H
  simp only [I,w] at H G ⊢
  linarith only [H,G]

#print axioms shadow_le
end Response.SATSign.Tagged