module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRetainedTotal
public import TrueFourCycleEffectiveSignedResourceProxyPathPhysicalPhaseTailBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set
open scoped Topology
noncomputable section

/-- One deterministic cutoff serves the exact native carrier, the
fixed rectangular head, and the t-dependent positive series tail. -/
theorem effective_proxy_signed_total_cut_eventually_large (o : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (n:ℝ))^2+(o:ℝ)≤(effectiveProxySignedTotalCut n:ℝ) := by
  let A := (2*(300:ℝ)^2+1)/Real.log 2
  have hLog₂ : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hLog₂' : Real.log (2:ℝ)≤1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hA : 1≤A := by
    unfold A
    rw [le_div_iff₀ hLog₂,one_mul]
    linarith
  have hLog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  filter_upwards [hLog.eventually_ge_atTop ((o:ℝ)+2)] with n hn
  let x := Real.log (n:ℝ)
  let d := effectiveProxyNativeLongRosterStart n
  have hx : (o:ℝ)+2≤x := hn
  have ho : 0≤(o:ℝ) := by positivity
  have hX : (o:ℝ)+1≤x^2 := by
    have hS := mul_nonneg (show 0≤x by linarith) (show 0≤x-1 by linarith)
    nlinarith only [hx,hS]
  have hC : A*x^2≤(d:ℝ) := Nat.le_ceil _
  have hC₀ : x^2≤(d:ℝ) :=
    (show x^2 ≤ A*x^2 by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hA (sq_nonneg x)).trans hC
  have hd : 1≤2*d := by
    have H : (1:ℝ)≤(d:ℝ) := by linarith
    have H' : 1≤d := by exact_mod_cast H
    omega
  unfold effectiveProxySignedTotalCut
  change x^2+(o:ℝ)≤((2*d-1:ℕ):ℝ)
  rw [Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith only [hC₀,hX]

#print axioms effective_proxy_signed_total_cut_eventually_large
end
end JSP960.TrueFourCycle
