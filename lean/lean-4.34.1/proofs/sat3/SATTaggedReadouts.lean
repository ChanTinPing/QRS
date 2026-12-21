module

public import SATTaggedExpansion
public import SATTaggedCredit
@[expose] public section

/-! Only the first two intensity coordinates enter the low-row costs. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Finset Real
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

def pair (Γ : ChannelLaw) := pushPair avoid_cont Γ Γ
def w (Γ : ChannelLaw) := age rate (pair Γ)
def r (Γ : ChannelLaw) (j : ℕ) := highBlueR rate Γ j 0

theorem Z_eq (Γ : ChannelLaw) : normal rate (pair Γ) = exp (w Γ 0) := by
  simp only [w,normal,age,mixed,highWMoment,mono,zero_add,pow_zero,pow_one,mul_one]

theorem price_diff (Γ : ChannelLaw) (k : ℕ) :
    w Γ k - w Γ (k+1) = rate * ∫ x : Input, x.2.val^(k+1)*(1-x.2.val) ∂(pair Γ).toMeasure := by
  simp only [w,age,mixed,mono,pow_zero,mul_one]
  rw [← mul_sub,sub_sub_sub_cancel_right,← integral_sub (compact_int (by fun_prop))
    (compact_int (by fun_prop))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [pow_succ _ (k+1)]
  ring

theorem first_price (Γ : ChannelLaw) : w Γ 0 - w Γ 1 = r Γ 1 := by
  simpa only [r,highBlueR,pair,pow_zero,pow_one,mul_one,zero_add] using price_diff Γ 0

theorem second_price (Γ : ChannelLaw) : w Γ 1 - w Γ 2 = r Γ 1 - r Γ 2 := by
  rw [price_diff]
  simp only [r,highBlueR,pair,pow_zero,pow_one,mul_one]
  rw [← mul_sub,← integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  ring

theorem price_mono (Γ : ChannelLaw) (k : ℕ) :
    w Γ (k+1) - w Γ (k+2) ≤ w Γ k - w Γ (k+1) := by
  rw [price_diff,price_diff]
  refine mul_le_mul_of_nonneg_left (integral_mono (compact_int (by fun_prop))
    (compact_int (by fun_prop)) ?_) rate_pos.le
  exact fun x => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one x.2.property.1 x.2.property.2 (Nat.le_succ _)) (sub_nonneg.mpr x.2.property.2)

theorem p_diff (Γ : ChannelLaw) (n : ℕ) :
    rowP Γ n * exp (w Γ 0) = diff 1 (full rate (pair Γ)) n 0 := by
  rw [← Z_eq,full_eq rate_pos.le]
  simpa only [rowP,pair,pow_one,zero_add] using (tag_mass rate_pos.le (pair Γ) n).symm

theorem row_one (Γ : ChannelLaw) : rowP Γ 1 = 1-exp (-r Γ 1) := by
  apply mul_right_cancel₀ (exp_pos (w Γ 0)).ne'
  rw [p_diff,sub_mul,one_mul,← exp_add,show -r Γ 1 + w Γ 0 = w Γ 1 by linarith only [first_price Γ]]
  simp only [diff,full,w,one_mul,zero_add]

theorem row_two (Γ : ChannelLaw) :
    rowP Γ 2 = 1-2*exp (-r Γ 1)+exp (-(2*r Γ 1-r Γ 2)) := by
  apply mul_right_cancel₀ (exp_pos (w Γ 0)).ne'
  rw [p_diff,add_mul,sub_mul,one_mul,mul_assoc,← exp_add,← exp_add,
    show -r Γ 1 + w Γ 0 = w Γ 1 by linarith only [first_price Γ],
    show -(2*r Γ 1-r Γ 2) + w Γ 0 = w Γ 2 by linarith only [first_price Γ,second_price Γ]]
  simp only [diff,full,w,one_mul,zero_add]
  ring

theorem row_anti (Γ : ChannelLaw) {j k : ℕ} (hjk : j ≤ k) : rowP Γ k ≤ rowP Γ j := by
  apply le_of_mul_le_mul_right _ (exp_pos (w Γ 0))
  rw [p_diff,p_diff,full_eq rate_pos.le,full_eq rate_pos.le]
  refine integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop)) fun x =>
    mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.2 x.2.property.2) (sub_le_self _ x.2.property.1) hjk)
      (pow_nonneg x.2.property.1 _)

theorem row_small {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) {j : ℕ} (hj : 0 < j) : rowP Γ j ≤ 0.18 := by
  refine le_trans (row_anti Γ hj) ?_
  rw [row_one]
  have h := (priceExp_bounds (x:=-0.1905) (n:=5) (by norm_num) (by decide)).1
  norm_num [priceExpCenter,priceExpError,sum_range_succ,Nat.factorial] at h
  have hl := exp_le_exp.mpr (neg_le_neg (rate₁ hc hm))
  unfold r
  linarith only [h,hl]

#print axioms row_small
#print axioms row_two
end Response.SATSign.Tagged