module

public import TrueFourCycleEffectiveSignedResourceProxyPathRetainedNearUnit
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- Uniform bare-row cost along the retained polylogarithmic segment.
This is a near-unit row bound, not the coarse 2^k row estimate. -/
theorem effective_proxy_local_retained_near_unit_rows
    {c v : ℝ} (hc : 0≤c) (hv : 0<v) (hvγ : v<canonicalBFLGamma) :
    ∀ᶠ n : ℕ in atTop,∀ k : ℕ,(k:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
      (1+nativeDegreeMovingStripe n (lowerCommonSteps n))^k≤2 := by
  filter_upwards [native_moving_stripe_uniform_small v 1 (Real.log 2) 1
    (by norm_num) (Real.log_pos (by norm_num)) (by simpa using hvγ),
    effective_core_polylog_ban_admitted (v:=v) (c:=c) hv hc,
    eventually_ge_atTop (12:ℕ)] with n hSmall hLength hn
  intro k hk
  let i := lowerCommonSteps n
  let D := sharedBFLD n i
  let δ := nativeDegreeMovingStripe n i
  have hD : 0<D := zero_lt_one.trans_le (native_moving_stripe_pointwise n hn i le_rfl).1
  have hδ : 0≤δ := (by positivity : 0≤1/Real.sqrt D).trans
    (native_moving_stripe_pointwise n hn i le_rfl).2.2.2.1
  have hP : (k:ℝ)*δ≤Real.log 2 := by
    have H := hSmall i le_rfl
    simp only [Nat.cast_one, pow_one,one_mul] at H
    refine (mul_le_mul_of_nonneg_right (hk.trans hLength) hδ).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0≤1/Real.sqrt D by positivity))
      (Real.rpow_nonneg (by positivity) _)).trans H
  calc
    _ ≤ (Real.exp δ)^k := pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp δ) _
    _ = Real.exp ((k:ℝ)*δ) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hP
    _ = _ := Real.exp_log (by norm_num)

#print axioms effective_proxy_local_retained_near_unit_rows
end
end JSP960.TrueFourCycle
