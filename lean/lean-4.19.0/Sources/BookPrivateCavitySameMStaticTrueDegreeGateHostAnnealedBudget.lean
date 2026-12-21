module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostInverseRootModel
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualLimitBound
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDriftBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongPrefixGuard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter Asymptotics JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

theorem degree_gate_absolute_grid_log_numbers (ν : ℝ) (hν : 0<ν) :
    ∀ᶠ N : ℕ in atTop,
      degreeGateWindowPoly (degreeGateAbsoluteWindowLength N)≤8192*(N:ℝ)^(ν/2) ∧
      (1/2:ℝ)^(degreeGateAbsoluteWindowLength N)≤(N:ℝ)^(-(10:ℝ)) := by
  let u := ν/24
  have hu : 0<u := by dsimp [u]; positivity
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hL := hCast.eventually ((isLittleO_log_rpow_atTop hu).bound (show (0:ℝ)<1 by norm_num))
  have hT := (tendsto_log_atTop.comp hCast).eventually_ge_atTop (max 1 (10/log 2))
  filter_upwards [hL,hT,eventually_ge_atTop (2:ℕ)] with N hL hT hN
  let x : ℝ := N
  let Q := degreeGateAbsoluteWindowLength N
  let L := Real.log x
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<N by omega)
  have hL1 : 1≤L := (le_max_left _ _).trans hT
  have hlog : L≤x^u := by
    change ‖L‖≤1*‖x^u‖ at hL
    rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hL1),
      abs_of_nonneg (Real.rpow_nonneg hx.le _),one_mul] at hL
  have hJ : ((Q:ℝ)+2)≤4*L^2 := by
    have hw : (Q:ℝ)<L^2+1 := by unfold Q degreeGateAbsoluteWindowLength; exact Nat.ceil_lt_add_one (sq_nonneg _)
    nlinarith [sq_nonneg (L-1)]
  have hJ0 : (1:ℝ)≤4*L^2 := by nlinarith [sq_nonneg (L-1)]
  have hJ2 : ((Q:ℝ)+2)^2 ≤ (4*L^2)^6 := by
    exact (pow_le_pow_left₀ (by positivity) hJ 2).trans (pow_le_pow_right₀ hJ0 (by norm_num))
  have hJ6 : (((Q:ℝ)+1)^2*(Q:ℝ))*((Q:ℝ)+2)^3 ≤ (4*L^2)^6 := by
    have h1 : (Q:ℝ)+1≤4*L^2 := by linarith
    have h0 : (Q:ℝ)≤4*L^2 := by linarith
    exact (show _≤((4*L^2)^2*(4*L^2))*(4*L^2)^3 by gcongr).trans_eq (by ring)
  have hPow : L^12≤x^(ν/2) := by
    have ht := pow_le_pow_left₀ (show 0≤L by linarith) hlog 12
    have hE : (x^u)^12=x^(ν/2) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
      congr 1
      norm_num [u]
      ring
    rwa [hE] at ht
  refine ⟨?_,?_⟩
  · change degreeGateWindowPoly Q≤8192*x^(ν/2)
    unfold degreeGateWindowPoly
    nlinarith only [hJ2,hJ6,hPow]
  · have h2 : 0<log (2:ℝ) := log_pos (by norm_num)
    have hA : 10≤L*log 2 := (div_le_iff₀ h2).mp ((le_max_right _ _).trans hT)
    have hL0 : 0≤L := by linarith
    have hs : 10*L≤(Q:ℝ)*log 2 := by
      have hJ' : L^2≤(Q:ℝ) := Nat.le_ceil _
      calc
        _≤(L*log 2)*L := mul_le_mul_of_nonneg_right hA hL0
        _=L^2*log 2 := by ring
        _≤_ := mul_le_mul_of_nonneg_right hJ' h2.le
    change ((1/2:ℝ)^Q)≤x^(-(10:ℝ))
    rw [←Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),
      Real.rpow_def_of_pos hx,Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one,zero_sub]
    exact Real.exp_le_exp.mpr (by change -log (2:ℝ)*(Q:ℝ)≤L*(-10); nlinarith only [hs])

theorem degree_gate_absolute_physical_polynomial_cap {a c ν : ℝ} (ha : 0<a) (hc : 0<c)
    (haη : a≤2*sharedCutEta) (hν : 0<ν) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let p := degreeAuxMass N i/degreeAuxMass N 0
      degreeGateAbsolutePhysicalCap N i a c ≤ (N:ℝ)^ν * (√h)⁻¹ * (N:ℝ)^2*p^2*h^2 := by
  let K := 16*Real.exp 4*2*8192*3*9+32*Real.exp 16*2*2*3^8
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hPow := ((tendsto_rpow_atTop (show 0<ν/2 by linarith)).comp hCast).eventually_ge_atTop K
  filter_upwards [hCast.eventually (degree_gate_actual_temporal_numbers ha),
    degree_gate_absolute_grid_log_numbers ν hν,hPow,eventually_ge_atTop (12:ℕ)] with N hTmp hJ hBig hN
  intro i hi h p
  let x : ℝ := N
  let J := degreeGateAbsoluteWindowLength N
  let L := degreeGateRowRounded x a h
  let H := 1+20*x^(-a/4)
  let Q := degreeGateModelQ h 1
  let S := (√h)⁻¹*x^2*p^2*h^2
  have hx0 : 0<x := by dsimp [x]; exact_mod_cast (show 0<N by omega)
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤N by omega)
  have hD := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hLo : x^a≤h := (Real.rpow_le_rpow_of_exponent_le hx1 haη).trans hD.2.2.1
  have hh : 0<h := (Real.rpow_pos_of_pos hx0 _).trans_le hLo
  have hh1 : 1≤h := by
    refine le_trans ?_ hLo
    rw [←Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 ha.le
  have hhN : h≤x := hD.2.2.2
  obtain ⟨_,_,hL,hH0,hH,_,_,_,_,_⟩ := hTmp h hLo hhN
  have hQ := degree_gate_model_q_le_inverse_sqrt hh
  have hQ0 : 0≤Q := Real.exp_nonneg _
  have hCold : 1+2*x^(-c)≤3 := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (neg_nonpos.mpr hc.le)
    rw [Real.rpow_zero] at h
    linarith
  have h1h : 1+2*h≤3*h := by linarith
  have hp : h=x*p^2 := degree_gate_density_physical_prefix N i
  have hMain : degreeGatePrefixMainCurvCap N J c p h H≤
      (16*Real.exp 4*2*8192*3*9)*x^(ν/2)*S := by
    unfold degreeGatePrefixMainCurvCap
    calc
      _≤16*Real.exp 4*2*(√h)⁻¹*(8192*x^(ν/2))*(3*x^2*p^2)*(3*h)^2 := by
        gcongr
        all_goals first | exact hJ.1 | (unfold degreeGateWindowPoly; positivity)
      _=_ := by dsimp [S,x]; ring
  have hTail : degreeGatePrefixTailCurvCap N J L h H ≤ (32*Real.exp 16*2*2*3^8)*S := by
    have hT : degreeGatePrefixTailCurvCap N J L h H≤
        32*Real.exp 16*2*(√h)⁻¹*x^2*(2*h)*x^(-(10:ℝ))*(3*h)^8 := by
      unfold degreeGatePrefixTailCurvCap; gcongr; exact hJ.2
    refine hT.trans ?_
    have hSeven : h^6≤x^6 := pow_le_pow_left₀ hh.le hhN _
    have hPower : x^(-(10:ℝ))*h^6*x≤1 := by
      calc
        _≤x^(-(10:ℝ))*x^6*x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSeven (by positivity)) hx0.le
        _=x^(-(10:ℝ))*x^(6:ℝ)*x^(1:ℝ) := by
          rw [Real.rpow_one]
          have hx6 : x^(6:ℝ)=x^(6:ℕ) := Real.rpow_natCast x 6
          rw [hx6]
        _=x^(-(3:ℝ)) := by rw [←Real.rpow_add hx0,←Real.rpow_add hx0]; norm_num
        _≤_ := by rw [←Real.rpow_zero x]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hReduced : x^2*h*x^(-(10:ℝ))*h^8≤x^2*p^2*h^2 := by
      calc
        _=(x^(-(10:ℝ))*h^6*x)*(x*h^3) := by ring
        _≤1*(x*h^3) := mul_le_mul_of_nonneg_right hPower (by positivity)
        _=_ := by nlinarith only [congrArg (fun y=>x*h^2*y) hp]
    dsimp only [S]
    calc
      _=(32*Real.exp 16*2*2*3^8)*(√h)⁻¹*(x^2*h*x^(-(10:ℝ))*h^8) := by ring
      _≤_ := (mul_le_mul_of_nonneg_left hReduced (by positivity)).trans_eq (by ring)
  have hS : 0≤S := by dsimp [S]; positivity
  have hX : 1≤x^(ν/2) := by rw [←Real.rpow_zero x]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hLast : K*x^(ν/2)≤x^ν := by
    change K≤x^(ν/2) at hBig
    calc
      _≤x^(ν/2)*x^(ν/2) := mul_le_mul_of_nonneg_right hBig (by positivity)
      _=_ := by rw [←Real.rpow_add hx0]; congr 1; ring
  change degreeGatePrefixMainCurvCap N J c p h H+degreeGatePrefixTailCurvCap N J L h H≤_
  calc
    _≤K*x^(ν/2)*S := by
      have hTail' := hTail.trans (show (32*Real.exp 16*2*2*3^8)*S≤
        (32*Real.exp 16*2*2*3^8)*x^(ν/2)*S by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hX) hS)
      dsimp only [K]
      linarith only [hMain,hTail']
    _≤_ := (mul_le_mul_of_nonneg_right hLast hS).trans_eq (by dsimp [S,x]; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
