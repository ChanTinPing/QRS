module

public import SATMixedMomentEnvelope
public import Response.SAT.FixedEnd
@[expose] public section

/-! Calibration turns a nonnegative variance price into a mixed-moment bound. -/

noncomputable section
namespace Response.SATSign
open MeasureTheory
open Response.ER (UnitInterval Law)
open Response.SAT

private theorem calibrated_centered_square {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν)
    (g : UnitInterval → ℝ) (hg : Continuous g) :
    (∫ p : Input, g p.1*(p.2.val-p.1.val)^2 ∂ν.toMeasure) =
      (∫ p : Input, g p.1*p.2.val^2 ∂ν.toMeasure)-(∫ x, g x*x.val^2 ∂ρ.toMeasure) := by
  let F (p : Input) := g p.1*p.2.val^2
  let G (p : Input) := p.2.val*(p.1.val*g p.1)
  let H (p : Input) := p.1.val*(p.1.val*g p.1)
  let R (x : UnitInterval) := x.val*(x.val*g x)
  have hF : Integrable F ν.toMeasure := compact_int (by unfold F; fun_prop)
  have hG : Integrable G ν.toMeasure := compact_int (by unfold G; fun_prop)
  have hH : Integrable H ν.toMeasure := compact_int (by unfold H; fun_prop)
  have hG' : (∫ p, G p ∂ν.toMeasure) = ∫ x, R x ∂ρ.toMeasure :=
    (hcal (fun x => x.val*g x) (by fun_prop)).2
  have hH' : (∫ p, H p ∂ν.toMeasure) = ∫ x, R x ∂ρ.toMeasure :=
    (hcal R (by unfold R; fun_prop)).1
  have he (p : Input) : g p.1*(p.2.val-p.1.val)^2 = F p-2*G p+H p := by
    unfold F G H
    ring
  have hR (x : UnitInterval) : R x = g x*x.val^2 := by unfold R; ring
  have hsum := integral_add (hF.sub (hG.const_mul 2)) hH
  simp only [Pi.sub_apply] at hsum
  rw [show (fun p : Input => g p.1*(p.2.val-p.1.val)^2) = fun p => F p-2*G p+H p from funext he,
    hsum, integral_sub hF (hG.const_mul 2),
    integral_const_mul, hG', hH']
  simp only [hR]
  change (∫ p, g p.1*p.2.val^2 ∂ν.toMeasure)-2*(∫ x, g x*x.val^2 ∂ρ.toMeasure)+_ = _
  ring

private theorem calibrated_variance_mixed {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν) (t : ℕ) :
    (∫ p : Input, p.1.val^t*(p.2.val-p.1.val)^2 ∂ν.toMeasure) = mixed ν 2 t-lawMoment ρ (t+2) := by
  rw [calibrated_centered_square hcal (fun x => x.val^t) (by fun_prop)]
  have h₁ (p : Input) : p.1.val^t*p.2.val^2 = mono 2 t p := mul_comm _ _
  simp only [h₁, ← pow_add, mixed, lawMoment]

private theorem calibrated_centered_square_le {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν)
    (g : UnitInterval → ℝ) (hg : Continuous g) (hgn : ∀ x, 0 ≤ g x) :
    (∫ p : Input, g p.1*(p.2.val-p.1.val)^2 ∂ν.toMeasure) ≤
      ∫ x, g x*(x.val*(1-x.val)) ∂ρ.toMeasure := by
  rw [calibrated_centered_square hcal g hg]
  have h := integral_mono
    (compact_int (P:=ν.toMeasure) (show Continuous (fun p : Input => g p.1*p.2.val^2) by fun_prop))
    (compact_int (show Continuous (fun p : Input => p.2.val*g p.1) by fun_prop)) (fun p => by
      rw [mul_comm p.2.val (g p.1), pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p.2.property.1 p.2.property.2) (hgn _))
  rw [(hcal g hg).2] at h
  have hG : Integrable (fun x : UnitInterval => x.val*g x) ρ.toMeasure := compact_int (by fun_prop)
  have hSq : Integrable (fun x : UnitInterval => g x*x.val^2) ρ.toMeasure := compact_int (by fun_prop)
  have he (x : UnitInterval) : g x*(x.val*(1-x.val)) = x.val*g x-g x*x.val^2 := by ring
  simp only [he]
  rw [integral_sub hG hSq]
  exact sub_le_sub_right h _

/-- A polynomial price majorizing both zero and the variance charge pays
for the true weighted conditional variance. -/
theorem calibrated_variance_price {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν)
    (t : ℕ) (z : ℝ) (F : UnitInterval → ℝ) (hF : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hp : ∀ x, (x.val^t-z)*(x.val*(1-x.val)) ≤ F x) :
    mixed ν 2 t-lawMoment ρ (t+2) ≤ (∫ x, F x ∂ρ.toMeasure)+z*(mixed ν 2 0-lawMoment ρ 2) := by
  let g (x : UnitInterval) := max 0 (x.val^t-z)
  have hg : Continuous g := by unfold g; fun_prop
  have hgn (x : UnitInterval) : 0 ≤ g x := le_max_left _ _
  have hI : Integrable (fun p : Input => p.1.val^t*(p.2.val-p.1.val)^2) ν.toMeasure := compact_int (by fun_prop)
  have hJ : Integrable (fun p : Input => z*(p.2.val-p.1.val)^2) ν.toMeasure := compact_int (by fun_prop)
  have hG : Integrable (fun p : Input => g p.1*(p.2.val-p.1.val)^2) ν.toMeasure := compact_int (by fun_prop)
  have h₁ := integral_mono (hI.sub hJ) hG (fun p => by
    have h := mul_le_mul_of_nonneg_right (le_max_right 0 (p.1.val^t-z)) (sq_nonneg (p.2.val-p.1.val))
    change p.1.val^t*(p.2.val-p.1.val)^2-z*(p.2.val-p.1.val)^2 ≤ _
    linarith only [h])
  simp only [Pi.sub_apply] at h₁
  rw [integral_sub hI hJ, integral_const_mul, calibrated_variance_mixed hcal] at h₁
  have h0 := calibrated_variance_mixed hcal 0
  simp only [pow_zero, one_mul, zero_add] at h0
  rw [h0] at h₁
  have h₂ := calibrated_centered_square_le hcal g hg hgn
  have h₃ := integral_mono (compact_int (P:=ρ.toMeasure) (show Continuous (fun x : UnitInterval =>
    g x*(x.val*(1-x.val))) by fun_prop)) (compact_int hF) (fun x => by
      unfold g
      by_cases h : x.val^t-z ≤ 0
      · rw [max_eq_left h, zero_mul]
        exact hn x
      · rw [max_eq_right (le_of_not_ge h)]
        exact hp x)
  linarith only [h₁, h₂, h₃]

/-- The selected null endpoint is recognized by its second moment alone,
using the square of the actual centered posterior. -/
theorem calibrated_second_eq_blind {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν) :
    mixed ν 2 0 = lawMoment ρ 2 ↔ ν = End.blind ρ := by
  constructor
  · intro h
    have hc := calibrated_variance_mixed hcal 0
    simp only [pow_zero, one_mul, zero_add, h, sub_self] at hc
    have hi : Integrable (fun p : Input=>(p.2.val-p.1.val)^2) ν.toMeasure := compact_int (by fun_prop)
    have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun p : Input=>sq_nonneg (p.2.val-p.1.val)) hi).mp hc
    have hd : ∀ᵐ p ∂ν.toMeasure, p.2.val=p.1.val := by
      filter_upwards [hae] with p hp
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
    exact mixed_ext fun s t => (End.diag_moment hcal hd s t).trans
      (End.diag_moment (End.blind_cal ρ) (End.blind_eq ρ) s t).symm
  · rintro rfl
    exact End.diag_moment (End.blind_cal ρ) (End.blind_eq ρ) 2 0

end Response.SATSign
