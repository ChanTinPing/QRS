module

public import SATTaggedActual
public import SATTaggedPrice
public import SATTaggedStationary
@[expose] public section

/-! Physically selected channel: the lower price is valid including
zero omitted intensity. The row multiplier is the exact warning fraction. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos rate_mem in_box regular)
local notation "actualP" => Response.SATModel.Boundary.prior

theorem actual_price (Γ : ChannelLaw) (hCal : Calibrated actualP Γ)
    {j : ℕ} (hj : 0 < j) :
    let M := pushPair avoid_cont Γ Γ
    let p := taggedP rate M j
    let excess := ∑' t, resid rate M j t * raw rate M 0 t
    (1-p)*(taggedAmount rate Γ j - normal rate M*(196/1000)/2 *
      highBlueR rate Γ j 0 * highBlueR rate Γ j 2) ≤ excess := by
  let M := pushPair avoid_cont Γ Γ
  have hp := highFull_mass_pos regular hCal
  have h₁ := highRetained_mass_pos M hj hp
  have hr (t : ℕ) := resid_nonneg rate_pos.le M hp j t
  dsimp only
  rcases (highBlue_mass_nn M j).eq_or_lt with hm|h₂
  · have hz (t : ℕ) := highBlueR_zeroMass (d:=rate) Γ j t hm.symm
    simp only [taggedAmount,hz,mul_zero,Finset.sum_const_zero,sub_zero]
    refine tsum_nonneg fun t => mul_nonneg (hr t) ?_
    exact integral_nonneg fun x =>
      mul_nonneg (mul_nonneg x.2.property.1 (pow_nonneg (sub_nonneg.mpr x.2.property.2) _))
        (pow_nonneg (sub_nonneg.mpr x.1.property.2) _)
  · have row (t : ℕ) : taggedP rate M j *
        highWarningRow (armPair rate Γ).toMeasure highArmPosterior highArmPrior 0 t ≤
        highWarningRow (armPair rate Γ).toMeasure highArmPosterior highArmPrior j t := by
      rw [← raw_eq,← raw_eq]
      exact sub_nonneg.mp (hr t)
    have H := highAverageOpp_readback (armPair rate Γ) (armPrior rate actualP) j
      ⟨tag_nonneg rate_pos.le M j,tag_le rate M j⟩ (positive_arm regular rate) (hCal.arm rate) row
    simp only [resid,raw_eq]
    rw [H.tsum_eq]
    exact price Γ rate_mem rate_pos.le in_box j (hCal.arm rate) hp h₁ h₂
      (by norm_num : (0:ℝ) ≤ 196/1000) actual_second

#print axioms actual_price
end Response.SATSign.Tagged
