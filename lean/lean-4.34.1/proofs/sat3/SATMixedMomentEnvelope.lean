module

public import SATPosteriorTriangle
@[expose] public section

/-! Conditional moment envelopes by reweighting with the untriggered posterior. -/

noncomputable section
namespace Response.SATSign
open Finset MeasureTheory
open Response.ER (Law UnitInterval)
open Response.SAT

/-- Reweighting the actual calibrated channel by `x^t * (1-p)` gives a
lower bound on every successive mixed-moment decrement. The upper mass
bound and lower first-moment bound may both be rounded outward. -/
theorem mixed_posterior_decrement {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν) (t j : ℕ)
    {a bU : ℝ} (ha : 0 ≤ a) (ha' : a ≤ lawMoment ρ (t+1)-mixed ν 2 t)
    (hb : 0 < lawMoment ρ t-lawMoment ρ (t+1)) (hU : lawMoment ρ t-lawMoment ρ (t+1) ≤ bU) :
    a^(j+1)/bU^j ≤ mixed ν (j+1) t-mixed ν (j+2) t := by
  let w (p : Input) := (1-p.2.val)*p.1.val^t
  let b := lawMoment ρ t-lawMoment ρ (t+1)
  let v := lawMoment ρ (t+1)-mixed ν 2 t
  let r := v/b
  let m := ν.toMeasure
  have hw (p : Input) : 0 ≤ w p :=
    mul_nonneg (sub_nonneg.mpr p.2.property.2) (pow_nonneg p.1.property.1 _)
  have hr : 0 ≤ r := div_nonneg (ha.trans ha') hb.le
  have he (k : ℕ) (p : Input) : w p*p.2.val^k = mono k t p-mono (k+1) t p := by
    unfold w mono
    rw [pow_succ]
    ring
  have hI (k : ℕ) : Integrable (fun p : Input => w p*p.2.val^k) m := by
    apply compact_int
    unfold w
    fun_prop
  have hE (k : ℕ) : (∫ p : Input, w p*p.2.val^k ∂m) = mixed ν k t-mixed ν (k+1) t := by
    simp only [he]
    rw [integral_sub (Shape.integrable ν k t) (Shape.integrable ν (k+1) t)]
    rfl
  have hd : mixed ν 0 t = lawMoment ρ t := by
    simpa only [mixed, mono, pow_zero, one_mul, lawMoment] using
      (hcal (fun x : UnitInterval => x.val^t) (by fun_prop)).1
  have hm : mixed ν 1 t = lawMoment ρ (t+1) := Shape.mean hcal t
  have hEb := hE 0
  have hEv := hE 1
  simp only [pow_zero, mul_one, hd, hm] at hEb
  simp only [pow_one, hm] at hEv
  have hB : Integrable w m := by simpa only [pow_zero, mul_one] using hI 0
  have hV : Integrable (fun p : Input => w p*p.2.val) m := by simpa only [pow_one] using hI 1
  let slope := ((j:ℝ)+1)*r^j
  let c := r^(j+1)-slope*r
  have hL : (∫ p : Input, c*w p+slope*(w p*p.2.val) ∂m) ≤ ∫ p : Input, w p*p.2.val^(j+1) ∂m := by
    refine integral_mono ((hB.const_mul c).add (hV.const_mul slope)) (hI (j+1)) fun p => ?_
    have h := mul_le_mul_of_nonneg_left (posteriorPower_tangent j hr p.2.property.1) (hw p)
    change c*w p+slope*(w p*p.2.val) ≤ _
    unfold c slope
    linarith only [h]
  rw [integral_add (hB.const_mul c) (hV.const_mul slope), integral_const_mul, integral_const_mul,
    hEb, hEv, hE] at hL
  change c*b+slope*v ≤ _ at hL
  have hv : r*b = v := div_mul_cancel₀ _ hb.ne'
  have hc : c*b+slope*v = b*r^(j+1) := by
    unfold c
    linear_combination -slope*hv
  rw [hc] at hL
  have hp := pow_le_pow_left₀ ha ha' (j+1)
  have hb' : (0:ℝ) < b := hb
  calc
    a^(j+1)/bU^j ≤ a^(j+1)/b^j := div_le_div_of_nonneg_left (pow_nonneg ha _)
      (pow_pos hb' _) (pow_le_pow_left₀ hb'.le hU _)
    _ ≤ v^(j+1)/b^j := div_le_div_of_nonneg_right hp (pow_nonneg hb'.le _)
    _ = b*r^(j+1) := by
      unfold r
      rw [div_pow, pow_succ b]
      field_simp [hb'.ne']
    _ ≤ _ := hL

/-- Sum the certified decrements to control any retained mixed moment. -/
theorem mixed_posterior_envelope {ρ : Law} {ν : ChannelLaw} (hcal : Calibrated ρ ν) (t n : ℕ)
    {a bU : ℝ} (ha : 0 ≤ a) (ha' : a ≤ lawMoment ρ (t+1)-mixed ν 2 t)
    (hb : 0 < lawMoment ρ t-lawMoment ρ (t+1)) (hU : lawMoment ρ t-lawMoment ρ (t+1) ≤ bU) :
    mixed ν (n+1) t ≤ lawMoment ρ (t+1)-(∑ j ∈ range n, a^(j+1)/bU^j) := by
  have he (k : ℕ) :
      (∑ j ∈ range k, (mixed ν (j+1) t-mixed ν (j+2) t)) = mixed ν 1 t-mixed ν (k+1) t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  have H := sum_le_sum (s:=range n) (fun j _=>mixed_posterior_decrement hcal t j ha ha' hb hU)
  rw [he] at H
  have hm : mixed ν 1 t = lawMoment ρ (t+1) := Shape.mean hcal t
  linarith only [H, hm]

end Response.SATSign
