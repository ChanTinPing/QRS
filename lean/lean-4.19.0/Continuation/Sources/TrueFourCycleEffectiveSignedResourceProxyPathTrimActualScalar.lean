module

public import TrueFourCycleEffectiveSignedResourceProxyPathTrimCountSmall
public import TrueFourCycleEffectiveSignedResourceProxyPathOmitRebaseScalar
public import TrueFourCycleEffectiveRelativeCoreBanGrowth
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Set Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Uniform short-core perturbation margin. Pay the actual finite
number of port occurrences, and the one exp(u) loss from upgrading a
positive global roster to the signed budget. This still leaves a
power of N after using the literal half-depth port estimate. -/
theorem effective_proxy_short_trim_scalar_eventually {c : ℝ} (hc : 0≤c) :
    ∀ᶠ N : ℕ in atTop,∀ L : ℕ,(L:ℝ)≤c*(1+Real.log (N:ℝ))^2 →
      ∀ {D u : ℝ},1≤D → u∈Icc 0 (degreeGateNormHorizon D) →
      let δ := 61481*((N:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      let k : ℝ := 2*(L:ℝ)+5
      k*δ≤1/2 ∧ (5*k*δ)*Real.exp u≤(N:ℝ)^(-sharedCutEta/4) := by
  let η := sharedCutEta
  have hη : 0<η := by norm_num [η,sharedCutEta]
  have hLarge := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((tendsto_rpow_atTop (show 0<η/8 by positivity)).eventually_ge_atTop (122962:ℝ))
  have hSmall := (((tendsto_rpow_neg_atTop (show 0<η/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_le_const (by norm_num : (0:ℝ)<1/2)
  filter_upwards [effective_core_polylog_ban_admitted (v:=η/8) (c:=5*(2*c+5))
    (by positivity) (by positivity),hLarge,hSmall,eventually_ge_atTop (1:ℕ)]
    with N hLog hN hTiny hN₁
  intro L hL D u hD hu δ k
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h1 : (1:ℝ)≤N := by exact_mod_cast hN₁
  have hD' : 0<D := zero_lt_one.trans_le hD
  have hS : 0<Real.sqrt D := Real.sqrt_pos.mpr hD'
  have hσ : 1≤(1+Real.log (N:ℝ))^2 := one_le_pow₀ (by linarith [Real.log_nonneg h1])
  have hk : 5*k≤(N:ℝ)^(η/8) := by
    apply le_trans _ hLog
    unfold k
    nlinarith only [hL,hσ]
  have hk0 : 0≤k := by unfold k;positivity
  have hExp : Real.exp u≤2*Real.sqrt D := by
    have H := Real.exp_le_exp.mpr (show 2*u≤2*degreeGateNormHorizon D by linarith [hu.2])
    rw [effective_proxy_phase_left_exp hD',show Real.exp (2*u)=(Real.exp u)^2 by
      rw [sq,←Real.exp_add];congr 1;ring] at H
    by_contra! hh
    have hh' := mul_self_lt_mul_self (by positivity : 0≤2*Real.sqrt D) hh
    nlinarith only [hh',H,Real.sq_sqrt hD'.le,hD]
  have hδ : 0≤δ := by unfold δ;positivity
  have H : (5*k*δ)*Real.exp u≤(N:ℝ)^(-η/4) := by
    calc
      _ ≤ ((N:ℝ)^(η/8)*δ)*(2*Real.sqrt D) := mul_le_mul
        (mul_le_mul_of_nonneg_right hk hδ) hExp (Real.exp_nonneg _) (by positivity)
      _ = ((N:ℝ)^(η/8)*122962)*((N:ℝ)^(-η/2)) := by
        unfold δ η
        field_simp [hS.ne']
        ring
      _ ≤ ((N:ℝ)^(η/8)*(N:ℝ)^(η/8))*((N:ℝ)^(-η/2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)
      _ = _ := by
        rw [←Real.rpow_add hN0,←Real.rpow_add hN0,show η/8+η/8+-η/2= -η/4 by ring]
  have hE : 1≤Real.exp u := Real.one_le_exp hu.1
  have hK : k*δ≤(5*k*δ)*Real.exp u := by
    have H' := mul_le_mul_of_nonneg_left hE (show 0≤5*k*δ by positivity)
    nlinarith only [H',mul_nonneg hk0 hδ]
  have hTiny' : (N:ℝ)^(-η / 4) ≤ 1/2 := by
    simpa only [Function.comp_apply, neg_div] using hTiny
  exact ⟨(hK.trans H).trans hTiny',H⟩

#print axioms effective_proxy_short_trim_scalar_eventually
end
end JSP960.TrueFourCycle
