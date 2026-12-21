module

public import SATTaggedReadouts
public import Mathlib.Algebra.Order.Ring.Pow
@[expose] public section

/-! Each higher intensity gets a tighter cap from its exact scalar
maximum. Bernoulli's inequality avoids derivatives at the endpoints. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

theorem peak_aux {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1-x)*x^k ≤ (k:ℝ)^k/((k:ℝ)+1)^(k+1) := by
  by_cases hk : k = 0
  · subst k
    simpa using sub_le_self (1:ℝ) hx
  by_cases hz : x = 0
  · simp only [hz,zero_pow hk,mul_zero];positivity
  have h₀ : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h₁ := hx.lt_of_ne (Ne.symm hz)
  let z : ℝ := k/((k+1)*x)
  have hz' : 0 ≤ z := by unfold z;positivity
  have h := one_add_mul_sub_le_pow ((by norm_num : (-1:ℝ) ≤ 0).trans hz') (k+1)
  rw [Nat.cast_succ] at h
  have hs : 1+(k+1:ℝ)*(z-1) = k*(1-x)/x := by
    unfold z
    field_simp
    ring
  rw [hs,show z = (k:ℝ)/((k+1)*x) from rfl,div_pow,mul_pow,pow_succ (k:ℝ),
    pow_succ x] at h
  field_simp at h ⊢
  linarith only [h]

def peak (k : ℕ) : ℝ := (k:ℝ)^k/((k:ℝ)+1)^(k+1)

theorem peak_cap {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (k : ℕ) :
    r Γ (k+1) ≤ 6.40018*(0.4291995953:ℝ)^2 * peak k := by
  have hm : mixed Γ 1 0 = priorMean := by rw [Shape.mean hc];simp [Shape.prior,priorMean]
  have he : rate * (∫ x : Input, (1-x.2.val) ∂(pair Γ).toMeasure) = rate * priorMean^2 := by
    have hme : mixed Γ 0 0 = 1 := by simp [mixed,mono]
    have h : rate * (∫ x : Input, x.2.val ∂(pair Γ).toMeasure) = rate * (1-priorMean^2) := by
      simpa only [highBlueR,pair,pow_zero,mul_one,zero_add,hme,hm,one_pow] using highBlueR_mixed rate Γ 0 0
    rw [integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop)),mul_sub,h]
    simp
    ring
  have hp : 0 ≤ peak k := by unfold peak;positivity
  have hu := mul_le_mul selected_warning_rate_bounds.2
    (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.4291990799).trans mean_bounds.1) mean_bounds.2 2)
    (sq_nonneg _) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hp)
  rw [← he,mul_assoc,← integral_mul_const]
  simp only [r,highBlueR,pair,pow_zero,mul_one]
  refine mul_le_mul_of_nonneg_left (integral_mono (compact_int (by fun_prop))
    (compact_int (by fun_prop)) ?_) rate_pos.le
  intro x
  have hx := sub_nonneg.mpr x.2.property.2
  have h := peak_aux hx k
  rw [sub_sub_cancel] at h
  dsimp only
  rw [pow_succ,mul_comm (1-x.2.val) (peak k),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hx

#print axioms peak_cap
end Response.SATSign.Tagged