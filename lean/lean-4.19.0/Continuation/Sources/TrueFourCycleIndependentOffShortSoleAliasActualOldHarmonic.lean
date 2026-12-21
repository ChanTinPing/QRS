module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offShortOldStoppedWidth (L a b N i : ℕ) : ℝ :=
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let S := degreeGateNormHorizon h
  72*Real.exp 2*(offShortReleaseOldCap L N:ℝ)*degreeGateModelQ h 1*
    ((a+b).choose a:ℝ)*S^(1+a+b)*((N:ℝ)*h)

/-- The one old-clock coefficient has only a polynomial in log N
after the actual stopped wheel and column have been combined.
Absorb it at a fixed exponent, not one depending on the cutoff. -/
theorem off_short_old_actual_harmonic (L a b : ℕ) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
        offShortOldStoppedWidth L a b N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  let v := offShortReleaseV
  let ω := offShortReleaseGradientExponent
  let u := 1+a+b
  let D : ℝ := 72*Real.exp 2*((a+b).choose a:ℝ)
  let K : ℝ := (12:ℝ)^4*28040*bflSignedWeight offDeepM 1 0
  have hK0 : 0 ≤ K := by unfold K bflSignedWeight; positivity
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hv : 0<v := off_short_release_exponents.1
  have hα : 0<v/(u:ℝ) := div_pos hv (by unfold u; positivity)
  have hNat : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hNat.eventually ((isLittleO_log_rpow_atTop hα).bound
    (show (0:ℝ)<1 by norm_num))
  have hLarge := ((tendsto_rpow_atTop hv).comp hNat).eventually_ge_atTop ((2*L+3:ℕ):ℝ)
  refine off_short_release_actual_harmonic_budget _ (8*K*D) (by positivity) ?_
  filter_upwards [hLog,hLarge,off_short_release_actual_harmonic_grid,
    off_short_release_cutoff_scalar L,eventually_ge_atTop (12:ℕ)] with N hLog hLarge hM hCut hN
  intro i hi
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let m := lowerCommonM₀ N-3*(i:ℝ)
  let S := degreeGateNormHorizon h
  let q := degreeGateModelQ h 1
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hi' : i≤actualCut offDeepEta N := by
    have hi0 := (Finset.mem_range.mp hi).le
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi0 ⊢
    exact hi0
  obtain ⟨_,_,hLo,hUp⟩ := wheel_integerCut_corridor hN
    (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi'
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  change (N:ℝ)^(2*offDeepEta) ≤ h at hLo
  change h ≤ (N:ℝ) at hUp
  have hh : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hLo
  have hm : 0 < m := by
    have hI : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
    unfold m
    linarith only [hM.1,hI]
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hSLog : S≤Real.log (N:ℝ) := by
    have hn3 : (3:ℝ)≤N := by exact_mod_cast (show 3≤N by omega)
    have hMass : 1+2*h≤(N:ℝ)^2 := by
      nlinarith only [hUp,mul_nonneg (show 0≤(N:ℝ)-3 by linarith) (show 0≤(N:ℝ)+1 by linarith)]
    have ht := Real.log_le_log (show 0<1+2*h by positivity) hMass
    rw [Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    unfold S degreeGateNormHorizon
    linarith only [ht]
  have hLog' : Real.log (N:ℝ)≤(N:ℝ)^(v/(u:ℝ)) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _),one_mul] using hLog
  have hPow : S^u≤(N:ℝ)^v := by
    refine (pow_le_pow_left₀ hS (hSLog.trans hLog') u).trans_eq ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]
    congr 1
    have hu : (u:ℝ)≠0 := by unfold u; positivity
    field_simp
  have hCap : (offShortReleaseOldCap L N:ℝ)≤2*(N:ℝ)^v := by
    unfold offShortReleaseOldCap
    change ((2*L+3:ℕ):ℝ) ≤ (N:ℝ)^v at hLarge
    have hCut' : ((offShortReleaseCutoff L N+1:ℕ):ℝ) ≤ (N:ℝ)^v := hCut.1
    push_cast at hCut' hLarge ⊢
    linarith only [hCut',hLarge]
  have hR : D*(offShortReleaseOldCap L N:ℝ)*S^u≤2*D*(N:ℝ)^(2*v) := by
    calc
      _ ≤ D*(2*(N:ℝ)^v)*(N:ℝ)^v := by gcongr
      _ = _ := by rw [show 2*v=v+v by ring,Real.rpow_add hN0]; ring
  have hInv : (D*(offShortReleaseOldCap L N:ℝ)*S^u)/h ≤
      2*D*(N:ℝ)^(2*v-2*offDeepEta) := by
    refine (div_le_div_of_nonneg_left (show 0≤D*(offShortReleaseOldCap L N:ℝ)*S^u by positivity)
      (Real.rpow_pos_of_pos hN0 _) hLo).trans ?_
    refine (div_le_div_of_nonneg_right hR (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv,←Real.rpow_neg hN0.le, mul_assoc,←Real.rpow_add hN0]
    ring_nf
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hq' : q≤(Real.sqrt h)⁻¹ := degree_gate_model_q_le_inverse_sqrt hh
  have hStep := off_short_release_step_factor (N:ℝ) m h q K ((N:ℝ)*h)
    (D*(offShortReleaseOldCap L N:ℝ)*S^u) ω hN0 hm hh hq hq'
    hK0 (by positivity) (by positivity)
  have hMargin : ω+2*v-2*offDeepEta≤ -offShortReleaseGamma := by
    norm_num [ω,v,offShortReleaseGradientExponent,offShortReleaseV,offFreshShortSigma,
      offDeepEta,offDeepM,offDeepGamma,offShortReleaseGamma]
  have hnPower := Real.rpow_le_rpow_of_exponent_le hN1 hMargin
  refine ⟨?_,?_⟩
  · have hGrad : 0 ≤ offShortReleaseGradientBound N i := by
      unfold offShortReleaseGradientBound
      rw [hEq]
      change 0 ≤ K*Real.sqrt (N:ℝ)*(N:ℝ)^ω / Real.sqrt h
      positivity
    have hFloor : 0 ≤ offShortReleaseLiveFloor N i := by
      change 0 ≤ m*h/6
      positivity
    have hWidth : 0 ≤ offShortOldStoppedWidth L a b N i := by
      change 0 ≤ 72*Real.exp 2*(offShortReleaseOldCap L N:ℝ)*q*
        ((a+b).choose a:ℝ)*S^u*((N:ℝ)*h)
      positivity
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hGrad) hFloor) hWidth
  · rw [div_self (mul_ne_zero hN0.ne' hh.ne'),mul_one] at hStep
    calc
      _ ≤ (3/m)*(4*K*(N:ℝ)^ω*(D*(offShortReleaseOldCap L N:ℝ)*S^u/h)) := by
        change (2*(K*Real.sqrt (N:ℝ)*(N:ℝ)^ω/Real.sqrt (sharedBFLD N i))/(m*h/6))*
          (72*Real.exp 2*(offShortReleaseOldCap L N:ℝ)*q*((a+b).choose a:ℝ)*
            S^u*((N:ℝ)*h))/(N:ℝ)^(3/2:ℝ) ≤ _
        rw [hEq]
        convert hStep using 1
        unfold D
        ring
      _ ≤ (3/m)*(4*K*(N:ℝ)^ω*(2*D*(N:ℝ)^(2*v-2*offDeepEta))) := by gcongr
      _ = (3/m)*((8*K*D)*(N:ℝ)^(ω+(2*v-2*offDeepEta))) := by rw [Real.rpow_add hN0]; ring
      _ ≤ _ := by
        rw [show ω+(2*v-2*offDeepEta)=ω+2*v-2*offDeepEta by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnPower (show 0≤8*K*D by positivity)) (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
