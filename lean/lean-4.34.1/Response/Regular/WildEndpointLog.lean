module

public import Response.Regular.UniformSoftRates
public import Response.Regular.EndpointSets
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def wildMass := exp (1+10^16) * exp (1+10^16) + 2*exp 1

theorem wild_endpoint_log {k F B u : ℝ} {s : ℕ}
    (hk : 1 ≤ k) (hs : s ≤ 4) (hf : 0 < F)
    (f : F ≤ 512*k^s * B) (b : softZ k^s * B ≤ wildMass)
    (scale : log (512*wildMass)+1 ≤ 6/10^13 * log k) (hu : |u| ≤ 1) :
    log F - u ≤ (1/10^12)*log k := by
  have h : 0 < k := zero_lt_one.trans_le hk
  have w : 0 < wildMass := by unfold wildMass; positivity
  have z : 0 < softZ k := exp_pos _
  have g : F ≤ (512*wildMass)*(k/softZ k)^s := by
    refine f.trans ?_
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left b (pow_nonneg h.le s)]
  have e := log_le_log hf g
  rw [log_mul (by positivity) (by positivity),log_pow,log_div h.ne' z.ne',
    softZ,log_exp] at e
  have sh : (s:ℝ) ≤ 4 := by exact_mod_cast hs
  linarith only [e,scale,(abs_le.mp hu).1,mul_le_mul_of_nonneg_right sh (log_nonneg hk)]

theorem uniform_wild_scale :
    ∀ᶠ k : ℕ in atTop, log (512*wildMass)+1 ≤ 6/10^13 * log k := by
  exact ((log_grows (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).const_mul_atTop
    (by norm_num : (0:ℝ) < 6/10^13)).eventually (eventually_ge_atTop _)

end Response.Regular
