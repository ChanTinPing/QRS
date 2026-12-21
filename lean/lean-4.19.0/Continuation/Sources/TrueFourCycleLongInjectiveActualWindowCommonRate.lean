module

public import TrueFourCycleLongInjectiveActualWindowRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Real Asymptotics JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.RemovalTerminalLaw
open scoped Topology
noncomputable section

/-- Extra factor for every fixed constant and rounding is absorbed
before the uniform physical time/shape supremum. -/
theorem eventually_longInjective_logCut_under_power (K v : ℝ) (hK : 0≤K) (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop, (longInjectiveMiddleLogCut N K:ℝ)≤(N:ℝ)^v := by
  let C := (36*Real.exp 2+K)/Real.log 2
  have hC : 0≤C := by unfold C; exact div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have hLo := (isLittleO_log_rpow_atTop hv).bound (show 0<1/(2*(C+1)) by positivity)
  have hPow := (tendsto_rpow_atTop hv).eventually_ge_atTop (2:ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hLo,
    tendsto_natCast_atTop_atTop.eventually hPow,eventually_ge_atTop (12:ℕ)] with N hLo hP hN
  let x := (N:ℝ)
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
  have hx : 0<x := zero_lt_one.trans_le hx1
  have hL := Real.log_nonneg hx1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hL,
    abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hLo
  have H := mul_le_mul_of_nonneg_left hLo (show 0≤C+1 by positivity)
  have hRe : (C+1)*(1/(2*(C+1))*x^v)=x^v/2 := by
    have hC1 : 0<C+1 := by linarith
    field_simp [hC1.ne']
    ring
  rw [hRe] at H
  change ((⌈C*Real.log x⌉₊:ℕ):ℝ)≤x^v
  refine (Nat.ceil_lt_add_one (mul_nonneg hC hL)).le.trans ?_
  nlinarith only [H,hL,hP]

theorem longInjective_common_geometric_clock_bill
    (J : ℕ) (X δ ξ : ℝ) (hX : 1≤X) (hδ : 0≤δ) (_hξ : 0≤ξ) (hJ : (J:ℝ)≤X) :
    let Y := ((J:ℝ)+3)^2*δ
    let η := 20000*(J:ℝ)*X^3*δ
    Y≤16*X^4*δ ∧ η≤20000*X^4*δ ∧
    4*η+2*ξ+10*Y≤80200*X^4*δ+2*ξ := by
  intro Y η
  have hW : (J:ℝ)+3≤4*X := by linarith
  have hp : X^2≤X^4 := pow_le_pow_right₀ hX (by norm_num)
  have hY : Y≤16*X^4*δ := by
    unfold Y
    apply mul_le_mul_of_nonneg_right _ hδ
    calc
      _ ≤ (4*X)^2 := pow_le_pow_left₀ (by positivity) hW _
      _ = 16*X^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  have hη : η≤20000*X^4*δ := by
    unfold η
    calc
      _ ≤ 20000*X*X^3*δ := by gcongr
      _ = _ := by ring
  refine ⟨hY,hη,?_⟩
  nlinarith only [hY,hη,show 0≤X^4*δ by positivity]

/-- Stable retained band prices, without a new stochastic event. -/
theorem eventually_longInjective_common_window_bill (q : ℕ) (K v : ℝ) (hK : 0≤K)
    (hv : 0<v) (hγ : 4*v<longInjectiveGamma)
    (hGain : longInjectiveSlack+4*v<3*longInjectiveGradGain/8) :
    ∀ᶠ N : ℕ in atTop,∀ i≤sharedBFLH N,
      let X := (N:ℝ)^v
      let h := sharedBFLD N i
      let J := longInjectiveMiddleLogCut N K
      let δ := longInjectiveDelta N i
      let ξ := longInjectiveLinkWindowError N i q J
      let Y := ((J:ℝ)+3)^2*δ
      let η := 20000*(J:ℝ)*X^3*δ
      Y≤1/10 ∧ η≤1 ∧
      (4*η+2*ξ+10*Y)*Real.sqrt h≤(N:ℝ)^(3*longInjectiveGradGain/8) := by
  let W := bflSignedWeight canonicalBFLM 1 0
  have hW := longInjective_weight_pos
  have he : 0<longInjectiveGamma-4*v := by linarith
  have hBudget := ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop).const_mul W
  rw [mul_zero] at hBudget
  have hMargin : 0<3*longInjectiveGradGain/8-(longInjectiveSlack+4*v) := by linarith
  have hComp := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop hMargin).eventually_ge_atTop (80200*W+2))
  filter_upwards [eventually_longInjective_logCut_under_power K v hK hv,
    eventually_longInjective_actual_window_rate q K hK v hv (by linarith),
    hBudget.eventually (eventually_le_nhds (show 0<(1/20000:ℝ) by norm_num)),hComp,
    eventually_ge_atTop (12:ℕ)] with N hJ hWin hSmall hComp hn
  intro i hi X h J δ ξ Y η
  let x := (N:ℝ)
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
  have hx : 0<x := zero_lt_one.trans_le hx1
  have hX : 1≤X := Real.one_le_rpow hx1 hv.le
  have hWn := hWin i hi
  obtain ⟨hδ,hDegree,hζ,hBase,hRow,hξU,hξRate⟩ := hWn
  have hξ : 0≤ξ := by
    change 0≤2*((2*(q:ℝ)*3^q+1)*δ+4*(J:ℝ)*δ+longInjectiveDegreeRelative N i)
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg
      (mul_nonneg (by positivity) hδ.1) (mul_nonneg (by positivity) hδ.1)) hDegree)
  obtain ⟨hY,hη,hM⟩ := longInjective_common_geometric_clock_bill J X δ ξ hX hδ.1 hξ hJ
  have hδU : δ≤W*x^(-longInjectiveGamma) :=
    mul_le_mul_of_nonneg_left
      (sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma) hn hi (by norm_num [canonicalBFLM])).2 hW.le
  have hX4 : X^4=x^(4*v) := by
    unfold X
    rw [←Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  have hD : X^4*δ≤1/20000 := by
    refine (mul_le_mul_of_nonneg_left hδU (by positivity : 0≤X^4)).trans ?_
    rw [hX4,show x^(4*v)*(W*x^(-longInjectiveGamma))=W*(x^(4*v)*x^(-longInjectiveGamma)) by ring,
      ←Real.rpow_add hx,show 4*v + -longInjectiveGamma= -(longInjectiveGamma-4*v) by ring]
    exact hSmall
  have hp := longInjective_density_pos hn hi
  have hS : Real.sqrt h=Real.sqrt x*sharedBFLp N i := by
    change Real.sqrt (x*(sharedBFLp N i)^2)=_
    rw [Real.sqrt_mul hx.le,Real.sqrt_sq_eq_abs,abs_of_pos hp]
  have hP : δ*Real.sqrt h=W*x^longInjectiveSlack := by
    unfold δ
    rw [hS,longInjective_delta_exact hn hi]
    change (W*x^longInjectiveSlack/(Real.sqrt x*sharedBFLp N i))*(Real.sqrt x*sharedBFLp N i)=_
    field_simp [(Real.sqrt_pos.2 hx).ne',hp.ne']
  have hMo : x^(longInjectiveSlack+v)≤x^(longInjectiveSlack+4*v) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  refine ⟨hY.trans (by linarith only [hD]),hη.trans (by linarith only [hD]),?_⟩
  calc
    _ ≤ (80200*X^4*δ+2*ξ)*Real.sqrt h :=
      mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)
    _ = 80200*W*x^(longInjectiveSlack+4*v)+2*(Real.sqrt h*ξ) := by
      rw [show (80200*X^4*δ+2*ξ)*Real.sqrt h =
        80200*X^4*(δ*Real.sqrt h)+2*(Real.sqrt h*ξ) by ring,hP,hX4]
      rw [show 80200*x^(4*v)*(W*x^longInjectiveSlack) =
        80200*W*(x^longInjectiveSlack*x^(4*v)) by ring,←Real.rpow_add hx]
    _ ≤ (80200*W+2)*x^(longInjectiveSlack+4*v) := by
      have H := hξRate.trans hMo
      linarith only [H]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hComp (Real.rpow_nonneg hx.le _)).trans_eq ?_
      rw [←Real.rpow_add hx]
      congr 1
      ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
