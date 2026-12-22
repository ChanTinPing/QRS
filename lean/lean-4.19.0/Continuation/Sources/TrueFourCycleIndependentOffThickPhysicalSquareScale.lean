module

public import TrueFourCycleIndependentOffThickPhysicalGradientReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Matrix Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- A fixed polynomial slack is ample on the thick bridge: the
actual all-pair stripe is used before taking a row/walk norm. -/
theorem off_thick_actual_square_scale {a : ℝ} (ha : 0<a) (haη : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ r i G,offThickPhysicalGuard N r a i G →
      let h := sharedBFLD N i
      ∀ base u v,u≠v →
        |((offThickNominalMatrix N i G base)^2) u v|≤(N:ℝ)^(1/1000:ℝ)*Real.sqrt h := by
  let b := longInjectiveGradGain
  let v := offLongRootV
  let σ := longInjectiveSlack
  let W := bflSignedWeight canonicalBFLM 1 0
  let κ := σ+3*v
  have hv : 0<v := by norm_num [v,offLongRootV,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hvg : v<longInjectiveGamma := by norm_num [v,offLongRootV,longInjectiveGradGain,
    longInjectiveGamma,longInjectiveEta,longInjectiveSlack,terminalUniformDegreeExponent,
    terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hk : 0<κ := add_pos longInjective_exponents.1 (by positivity)
  have hSpace : κ<(1/1000:ℝ) := by
    norm_num [κ,σ,v,offLongRootV,longInjectiveGradGain,longInjectiveSlack,
      terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hNat : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hConst := ((tendsto_rpow_atTop (show 0<1/1000-κ by linarith)).comp hNat).eventually_ge_atTop
    (8+28*1001*W)
  filter_upwards [off_thick_actual_matrix_envelope ha haη,off_long_root_actual_clock_numbers,
      eventually_longInjective_actual_window_rate 0 10 (by norm_num) v hv hvg,hConst,
      eventually_ge_atTop (12:ℕ)] with N hM hNum hWin hConst hN
  intro r i G hg h base u w huw
  have hi : i≤sharedBFLH N := hg.2.1.1
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  let δ := longInjectiveDelta N i
  let p := sharedBFLp N i
  let X := (N:ℝ)^v
  let ε := δ+longInjectiveDegreeRelative N i+1/(N:ℝ)
  have hp := longInjective_density_pos hN hi
  have h1 := (hNum i hi).1
  have hh := zero_lt_one.trans_le h1
  have hhN := (native_moving_stripe_pointwise N hN i hi).2.1
  have hs : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have hRoot : Real.sqrt h=Real.sqrt (N:ℝ)*p := by
    change Real.sqrt ((N:ℝ)*p^2)=_
    rw [Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le]
  have hpδ : δ*Real.sqrt h=W*(N:ℝ)^σ := by
    rw [show δ=longInjectiveDelta N i by rfl,longInjective_delta_exact hN hi,hRoot]
    change (W*(N:ℝ)^σ/(Real.sqrt (N:ℝ)*p))*(Real.sqrt (N:ℝ)*p)=_
    exact div_mul_cancel₀ _ (mul_ne_zero (Real.sqrt_pos.2 hN0).ne' (show p ≠ 0 from hp.ne'))
  let ξ := longInjectiveLinkWindowError N i 0 (longInjectiveMiddleLogCut N 10)
  have hξ := (hWin i hi).2.2.2.2.2.2
  have hε' : ε*Real.sqrt h≤(N:ℝ)^κ+1 := by
    have hA : δ+longInjectiveDegreeRelative N i≤ξ := by
      unfold ξ longInjectiveLinkWindowError longInjectiveLinkBaseError δ
      have hhδ := (hNum i hi).2.1
      have hd := (hWin i hi).2.1
      nlinarith only [hhδ,hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (longInjectiveMiddleLogCut N 10)) hhδ]
    have hB : 1/(N:ℝ)*Real.sqrt h≤1 := by
      have hR : Real.sqrt h≤(N:ℝ) := by
        refine (Real.sqrt_le_sqrt hhN).trans ?_
        exact (Real.sqrt_le_iff.mpr ⟨hN0.le,by nlinarith only [hN1]⟩)
      rw [one_div,inv_mul_le_iff₀ hN0,mul_one]
      exact hR
    have H := (mul_le_mul_of_nonneg_right hA hs.le).trans
      (show ξ*Real.sqrt h≤(N:ℝ)^(σ+v) by simpa [ξ,σ,mul_comm] using hξ)
    have hE := Real.rpow_le_rpow_of_exponent_le hN1 (show σ+v≤κ by unfold κ; linarith)
    unfold ε
    linarith only [H.trans hE,hB]
  have hXδ : X^3*δ*Real.sqrt h=W*(N:ℝ)^κ := by
    rw [mul_assoc,hpδ]
    unfold X κ
    rw [←Real.rpow_mul_natCast hN0.le]
    have hP : (N:ℝ)^σ*(N:ℝ)^(v*↑(3:ℕ))=(N:ℝ)^(σ+3*v) := by
      rw [←Real.rpow_add hN0]
      congr 1
      norm_num only [Nat.cast_ofNat]
      ring
    calc
      _ = W*((N:ℝ)^σ*(N:ℝ)^(v*↑(3:ℕ))) := by ring
      _ = _ := congrArg (W * ·) hP
  have hQ : 2*p/Real.sqrt h≤2 := by
    rw [hRoot]
    have hS : 1≤Real.sqrt (N:ℝ) := Real.one_le_sqrt.mpr hN1
    apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 hN0) hp)).mpr
    linarith only [mul_le_mul_of_nonneg_right hS (show 0≤2*p by positivity)]
  have hOff := (hM r i G hg base).2.2.2.2.2 u w huw
  refine hOff.trans ?_
  have hP : (3*ε*h+2*p+28*(1001*X^3*δ)*h)/Real.sqrt h≤
      (6+28*1001*W+2)*(N:ℝ)^κ := by
    have h1κ : 1≤(N:ℝ)^κ := Real.one_le_rpow hN1 hk.le
    have H : (3*ε*h+2*p+28*(1001*X^3*δ)*h)/Real.sqrt h=
        3*(ε*Real.sqrt h)+2*p/Real.sqrt h+28*1001*(X^3*δ*Real.sqrt h) := by
      have hDiv : h/Real.sqrt h=Real.sqrt h :=
        (div_eq_iff hs.ne').mpr (Real.mul_self_sqrt hh.le).symm
      rw [add_div,add_div,mul_div_assoc (3*ε) h,mul_div_assoc (28*(1001*X^3*δ)) h,hDiv]
      ring
    rw [H,hXδ]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hε' (by norm_num : (0:ℝ)≤3)) hQ) (le_refl _)).trans ?_
    linarith only [h1κ]
  apply (div_le_iff₀ hs).mp
  refine hP.trans ?_
  have H : (8+28*1001*W)≤(N:ℝ)^(1/1000-κ) := hConst
  calc
    _ = (8+28*1001*W)*(N:ℝ)^κ := by ring
    _ ≤ (N:ℝ)^(1/1000-κ)*(N:ℝ)^κ := mul_le_mul_of_nonneg_right H (by positivity)
    _ = (N:ℝ)^(1/1000:ℝ) := by rw [←Real.rpow_add hN0, sub_add_cancel]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
