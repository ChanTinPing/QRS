module

public import SATGapRigidity
public import SATSelectedHighEnvelope
public import Response.SATSign.FaceHighTaylor
public import Response.SAT.Scores
public import Response.SAT.FixedEnd
@[expose] public section

/-! The selected no-information comparison with its checked scalar tangent. -/

noncomputable section
namespace Response.SATSign
open MeasureTheory Set Real
open Response.SAT
open SAT.Reflection (line penalty costPair stationary_compare poisson_gram calibrated_hit unit batch_hit)
open SATModel.Boundary (rate rate_pos regular stationary second_pos)
local notation "P" => SATModel.Boundary.prior
local notation "k₀" => (-2/5 : ℝ)

private def nullExp (t : ℝ) : ℝ := Real.exp (k₀*t)

private theorem nullExp_deriv (t : ℝ) : HasDerivAt nullExp (k₀*nullExp t) t := by
  unfold nullExp
  convert ((hasDerivAt_id' t).const_mul k₀).exp using 1
  ring

private def J₀ : ℝ := 5/2*(1-nullExp 1)
private def J₁ : ℝ := 25/4-35/4*nullExp 1
private def J₂ : ℝ := 125/4-185/4*nullExp 1

private theorem nullInt_zero : (∫ t in (0:ℝ)..1, nullExp t) = J₀ := by
  have h (t : ℝ) : HasDerivAt (fun x=> (-5/2:ℝ)*nullExp x) (nullExp t) t := by
    convert (nullExp_deriv t).const_mul (-5/2) using 1
    ring
  have hC : Continuous nullExp := by unfold nullExp; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (by fun_prop)
    (fun t _=>h t) (hC.intervalIntegrable _ _)]
  unfold J₀ nullExp
  simp only [mul_zero, exp_zero]
  ring

private theorem nullInt_one : (∫ t in (0:ℝ)..1, t*nullExp t) = J₁ := by
  have h (t : ℝ) : HasDerivAt (fun x=> ((-5/2:ℝ)*x-25/4)*nullExp x) (t*nullExp t) t := by
    convert ((((hasDerivAt_id' t).const_mul (-5/2)).sub_const (25/4)).mul (nullExp_deriv t)) using 1
    ring
  have hC : Continuous nullExp := by unfold nullExp; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (by fun_prop)
    (fun t _=>h t) ((continuous_id.mul hC).intervalIntegrable _ _)]
  unfold J₁ nullExp
  simp only [mul_zero, exp_zero, mul_one]
  ring

private theorem nullInt_two : (∫ t in (0:ℝ)..1, t^2*nullExp t) = J₂ := by
  have h (t : ℝ) : HasDerivAt
      (fun x=> ((-5/2:ℝ)*x^2-25/2*x-125/4)*nullExp x) (t^2*nullExp t) t := by
    convert (((((hasDerivAt_id' t).pow 2).const_mul (-5/2)).sub
      ((hasDerivAt_id' t).const_mul (25/2))).sub_const (125/4)).mul (nullExp_deriv t) using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring
  have hC : Continuous nullExp := by unfold nullExp; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (by fun_prop)
    (fun t _=>h t) (((continuous_id.pow 2).mul hC).intervalIntegrable _ _)]
  unfold J₂ nullExp
  simp only [mul_zero, exp_zero, mul_one]
  ring

private theorem nullExp_one_box : 0.67032004603563 ≤ nullExp 1 ∧ nullExp 1 ≤ 0.67032004603565 := by
  obtain ⟨hl,hu⟩ := priceExp_bounds (x:=k₀) (n:=16) (by norm_num) (by decide)
  norm_num [priceExpCenter, priceExpError, Finset.sum_range_succ, Nat.factorial] at hl hu
  unfold nullExp
  simp only [mul_one]
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

private def nullTangentR : ℝ := J₂/J₁

private theorem nullJ₁_pos : 0<J₁ := by
  unfold J₁
  linarith only [nullExp_one_box.2]

private theorem nullTangentR_box : 0.64387348 ≤ nullTangentR ∧ nullTangentR ≤ 0.64387350 := by
  unfold nullTangentR
  constructor
  · apply (le_div_iff₀ nullJ₁_pos).mpr
    unfold J₂ J₁
    linarith only [nullExp_one_box.2]
  · apply (div_le_iff₀ nullJ₁_pos).mpr
    unfold J₂ J₁
    linarith only [nullExp_one_box.1]

private theorem nullTangent_zero : (∫ t in (0:ℝ)..1, line nullTangentR k₀ t*t) = 0 := by
  have hC : Continuous nullExp := by unfold nullExp; fun_prop
  have h₁ : IntervalIntegrable (fun t=>t*nullExp t) volume 0 1 :=
    (continuous_id.mul hC).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t=>t^2*nullExp t) volume 0 1 :=
    ((continuous_id.pow 2).mul hC).intervalIntegrable _ _
  have he (t : ℝ) : line nullTangentR k₀ t*t = nullTangentR*(t*nullExp t)-t^2*nullExp t := by
    unfold line nullExp
    ring
  simp only [he]
  rw [intervalIntegral.integral_sub (h₁.const_mul _) h₂, intervalIntegral.integral_const_mul,
    nullInt_one, nullInt_two]
  unfold nullTangentR
  rw [div_mul_cancel₀ _ nullJ₁_pos.ne', sub_self]

private theorem nullTangent_upper : (∫ t in (0:ℝ)..1, line nullTangentR k₀ t) ≤ 0.145981 := by
  have hC : Continuous nullExp := by unfold nullExp; fun_prop
  have h₀ := hC.intervalIntegrable (μ:=volume) (0:ℝ) 1
  have h₁ : IntervalIntegrable (fun t=>t*nullExp t) volume 0 1 :=
    (continuous_id.mul hC).intervalIntegrable _ _
  have he (t : ℝ) : line nullTangentR k₀ t = nullTangentR*nullExp t-t*nullExp t := by
    unfold line nullExp
    ring
  simp only [he]
  rw [intervalIntegral.integral_sub (h₀.const_mul _) h₁, intervalIntegral.integral_const_mul,
    nullInt_zero, nullInt_one]
  have hj : J₀ ≤ 0.82419989 := by unfold J₀; linarith only [nullExp_one_box.1]
  have hj' : 0.38469959 ≤ J₁ := by unfold J₁; linarith only [nullExp_one_box.2]
  have hj₀ : 0≤J₀ := by unfold J₀; linarith only [nullExp_one_box.2]
  have h := mul_le_mul nullTangentR_box.2 hj hj₀ (by norm_num)
  linarith only [h, hj']

/-- The null-side score uses the actual null warning-pair response and
the exact calibrated moment penalty at the numerical tangent. -/
theorem selected_null_score_tangent {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) :
    score rate ν+2*rate*penalty 0.643873 (End.blind P) ν ≤ 0.145981*costPair rate (End.blind P) ν := by
  let μ := End.blind P
  have hμ : Calibrated P μ := End.blind_cal P
  have hμ' : μ = transform rate μ := End.blind_fixed regular stationary
  have hr : nullTangentR ∈ Ioc (0:ℝ) 1 :=
    ⟨by linarith only [nullTangentR_box.1], by linarith only [nullTangentR_box.2]⟩
  have h := stationary_compare rate_pos.le regular stationary hμ hcal hμ' hfix hr nullTangent_zero
  have hzero : score rate μ = 0 := End.blind_zero P rate
  rw [hzero, sub_zero] at h
  change score rate ν+2*rate*penalty nullTangentR μ ν ≤
    (∫ t in (0:ℝ)..1, line nullTangentR k₀ t)*costPair rate μ ν at h
  have hG := poisson_gram rate_pos.le regular (calibrated_hit hμ hμ) (calibrated_hit hcal hcal)
  have hG₀ := hG 0 (by simp [unit]) 0 (by simp [unit]) 1 (-1)
  simp only [add_zero, zero_div, along_zero, batch_hit] at hG₀
  have hC : 0≤costPair rate μ ν := by unfold costPair; linarith only [hG₀]
  have hμν := calibrated_gap_nonneg regular hμ hcal second_pos
  have hνμ := calibrated_gap_nonneg regular hcal hμ second_pos
  have hδ : 0.643873≤nullTangentR := by linarith only [nullTangentR_box.1]
  have hP : penalty 0.643873 μ ν≤penalty nullTangentR μ ν := by
    unfold penalty
    exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hδ _) hμν)
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hδ _) hνμ)
  have hpen := mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num : (0:ℝ)≤2) rate_pos.le)
  exact (add_le_add_right hpen _).trans (h.trans (mul_le_mul_of_nonneg_right nullTangent_upper hC))

end Response.SATSign
