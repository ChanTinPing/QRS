module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOrdinaryStoppedAll
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_native_minimal_ordinary_actual_harmonic (L : ℕ) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
        (64*((offShortReleaseCutoff L N:ℝ)+2)^9*offNativeNestedLeftStoppedWidth L N i))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  let v := offShortReleaseV
  let ω := offShortReleaseGradientExponent
  let D : ℝ := 4608*Real.exp 2
  let K : ℝ := (12:ℝ)^4*28040*bflSignedWeight offDeepM 1 0
  have hv : 0<v := off_short_release_exponents.1
  refine off_short_release_actual_harmonic_budget _ (4*K*D*2^16) (by unfold K D bflSignedWeight; positivity) ?_
  filter_upwards [off_short_release_actual_harmonic_grid,off_short_release_cutoff_scalar L,
    eventually_ge_atTop (12:ℕ)] with N hM hCut hN
  intro i hi
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let m := lowerCommonM₀ N-3*(i:ℝ)
  let q := degreeGateModelQ h 1
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hi' : i≤actualCut offDeepEta N := by
    have hEta : sharedCutEta=offDeepEta := by norm_num [sharedCutEta,offDeepEta]
    rw [←hEta]
    exact (Finset.mem_range.mp hi).le
  obtain ⟨_,_,hLo,hUp⟩ := wheel_integerCut_corridor hN
    (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi'
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  change (N:ℝ)^(2*offDeepEta) ≤ h at hLo
  have hh : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hLo
  have hm : 0< m := by
    have hI : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
    unfold m
    linarith only [hM.1,hI]
  let J := offShortReleaseCutoff L N
  have hJ : (J:ℝ)+2≤2*(N:ℝ)^v := by
    have hJ1 := hCut.1
    push_cast at hJ1
    change (J:ℝ)+1 ≤ (N:ℝ)^v at hJ1
    have hNv : 1≤(N:ℝ)^v := Real.one_le_rpow hN1 hv.le
    linarith only [hJ1,hNv]
  have hJP : ((J:ℝ)+2)^16≤2^16*(N:ℝ)^(16*v) := by
    refine (pow_le_pow_left₀ (by positivity) hJ 16).trans_eq ?_
    rw [mul_pow,←Real.rpow_mul_natCast hN0.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hInv : (D*((J:ℝ)+2)^16)/h ≤
      D*2^16*(N:ℝ)^(16*v-2*offDeepEta) := by
    refine (div_le_div_of_nonneg_left (show 0≤D*((J:ℝ)+2)^16 by positivity)
      (Real.rpow_pos_of_pos hN0 _) hLo).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJP (by unfold D; positivity))
      (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv,←Real.rpow_neg hN0.le]
    calc
      _ = (D*2^16)*((N:ℝ)^(16*v)*(N:ℝ)^(-(2*offDeepEta))) := by ring
      _ = _ := by rw [←Real.rpow_add hN0,sub_eq_add_neg]
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hq' : q≤(Real.sqrt h)⁻¹ := degree_gate_model_q_le_inverse_sqrt hh
  have hK : 0≤K := by unfold K bflSignedWeight; positivity
  have hW : 0≤(N:ℝ)*h := mul_nonneg hN0.le hh.le
  have hD : 0≤D*((J:ℝ)+2)^16 := by unfold D; positivity
  have hStep := off_short_release_step_factor (N:ℝ) m h q K ((N:ℝ)*h)
    (D*((J:ℝ)+2)^16) ω hN0 hm hh hq hq' hK hW hD
  have hMargin : ω+16*v-2*offDeepEta≤ -offShortReleaseGamma := by
    norm_num [ω,v,offShortReleaseGradientExponent,offShortReleaseV,offFreshShortSigma,
      offDeepEta,offDeepM,offDeepGamma,offShortReleaseGamma]
  have hnPower := Real.rpow_le_rpow_of_exponent_le hN1 hMargin
  refine ⟨?_,?_⟩
  · have hGrad : 0≤offShortReleaseGradientBound N i := by
      unfold offShortReleaseGradientBound
      rw [hEq]
      change 0≤K*Real.sqrt (N:ℝ)*(N:ℝ)^ω/Real.sqrt h
      positivity
    have hFloor : 0≤offShortReleaseLiveFloor N i := by
      change 0 ≤ m*h/6
      positivity
    have hWidth : 0≤(64*((offShortReleaseCutoff L N:ℝ)+2)^9*offNativeNestedLeftStoppedWidth L N i) := by
      change (0 ≤ 64*((J:ℝ)+2)^9*(72*Real.exp 2*((J:ℝ)+2)^7*q*((N:ℝ)*h)))
      positivity
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hGrad) hFloor) hWidth
  · rw [div_self (mul_ne_zero hN0.ne' hh.ne'),mul_one] at hStep
    calc
      _ ≤ (3/m)*(4*K*(N:ℝ)^ω*(D*((J:ℝ)+2)^16/h)) := by
        change ((2*(K*Real.sqrt (N:ℝ)*(N:ℝ)^ω/Real.sqrt (sharedBFLD N i))/(m*h/6)) *
          (64*((J:ℝ)+2)^9*(72*Real.exp 2*((J:ℝ)+2)^7*q*((N:ℝ)*h)))/(N:ℝ)^(3/2:ℝ) ≤ _)
        rw [hEq]
        convert hStep using 1; unfold D; ring
      _ ≤ (3/m)*(4*K*(N:ℝ)^ω*(D*2^16*(N:ℝ)^(16*v-2*offDeepEta))) := by gcongr
      _ = (3/m)*((4*K*D*2^16)*(N:ℝ)^(ω+(16*v-2*offDeepEta))) := by rw [Real.rpow_add hN0]; ring
      _ ≤ _ := by
        rw [show ω+(16*v-2*offDeepEta)=ω+16*v-2*offDeepEta by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnPower (by unfold D; positivity)) (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
