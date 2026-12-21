module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostAnnealedActual
public import TerminalDegreeLateEnergyThinPredictorCurvature
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter MeasureTheory intervalIntegral JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators Interval
noncomputable section

theorem degree_gate_thin_absolute_physical_polynomial_cap {a c ν : ℝ} (ha : 0<a) (hc : 0<c)
    (haη : a≤2*lateDegreeThinEta) (hν : 0<ν) :
    ∀ᶠ N : ℕ in atTop,∀ i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N,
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
  have hD := wheel_integerCut_corridor hN (show 0≤lateDegreeThinEta by norm_num [lateDegreeThinEta])
    (show lateDegreeThinEta≤1/2 by norm_num [lateDegreeThinEta]) i hi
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

set_option maxHeartbeats 700000 in
theorem degree_gate_thin_actual_annealed_raw_rate {c ν : ℝ}
    (hc : 0<c) (hca : 6*c≤lateDegreeThinA) (hcm : 6*c≤1/2) (hν : 0<ν) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ, i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N→∀ base : Offer,
      let h := sharedBFLD N i
      let p := sharedBFLp N i
      guardedHostMean (physicalCompleteOffers N) (degreeGateThinStrongPrefix N r)
        (fun g=>∑ e∈g.toFinset,|degreeGatePhysicalRawDrift N g base e|) i 0 (physicalCompleteGraph N)≤
      (N:ℝ)^ν*(√h)⁻¹*(N:ℝ)^2*p^2*h^2 := by
  have ha : 0<lateDegreeThinA := by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM]
  have haη : lateDegreeThinA≤2*lateDegreeThinEta := by
    norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM,lateDegreeThinEta]
  filter_upwards [degree_gate_actual_prefix_curvature_abs_portable (by norm_num [lateDegreeThinEta])
    (by norm_num [lateDegreeThinEta]) lateDegreeThinJ hc hca haη hcm (by norm_num)
    (by norm_num [lateDegreeThinEta]),
    degree_gate_thin_absolute_physical_polynomial_cap ha hc haη hν] with N hCurv hCap
  intro r i hi base h p
  let T := physicalCompleteOffers N
  let G := physicalCompleteGraph N
  let P := degreeGateThinStrongPrefix N r
  let B := (N:ℝ)^ν*(√h)⁻¹*(N:ℝ)^2*p^2*h^2
  let F := fun g b=>(1-b)*degreeGatePhysicalCurvLimitAbs N g base b
  change guardedHostMean T P _ i 0 G≤B
  have hWeight : ContinuousOn (fun b : ℝ=>1-b) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hCont (g : Graph) : ContinuousOn (F g) (Set.Icc 0 1) :=
    hWeight.mul (degree_gate_physical_curv_limit_abs_continuousOn N g base)
  refine (degree_gate_guarded_mean_mono_terminal T P _ (fun g=>∫ b in (0:ℝ)..1,F g b) i 0 G ?_).trans ?_
  · intro g hg₀
    have hg : P i g := by simpa using hg₀
    have H := complete_accepted_geometry hg.1.1.2.1
    have hSupport : (physicalCompleteGraph N).toFinset.filter (fun e=>e∈g)=g.toFinset := by
      ext e
      constructor
      · intro he
        exact List.mem_toFinset.mpr (mem_filter.mp he).2
      · intro he
        have hE := H.2.2 e (List.mem_toFinset.mp he)
        apply mem_filter.mpr
        exact ⟨List.mem_toFinset.mpr (Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr hE)),List.mem_toFinset.mp he⟩
    have hInt := degree_gate_physical_raw_drift_abs_le N g base H.1
    unfold degreeGatePhysicalRawDriftAbs at hInt
    rwa [hSupport] at hInt
  · rw [degree_gate_guarded_mean_integral T P F hCont,←show (∫ _ in (0:ℝ)..1,B)=B by simp]
    have hC : IntervalIntegrable (fun b=>guardedHostMean T P (fun g=>F g b) i 0 G) volume 0 1 :=
      (degree_gate_guarded_mean_continuousOn T P F hCont i 0 G).intervalIntegrable_of_Icc zero_le_one
    apply intervalIntegral.integral_mono_on zero_le_one hC intervalIntegrable_const
    intro b hb
    have hb' : b∈Set.Icc (0:ℝ) 1 := hb
    have hN0 : 0≤(N:ℝ) := Nat.cast_nonneg _
    have hB : 0≤B := by dsimp [B]; positivity
    have hBase := degree_gate_guarded_mean_restrict T P (lateDegreePortableGuard lateDegreeThinEta lateDegreeThinA lateDegreeThinJ N)
      (fun g=>degreeGatePhysicalCurvLimitAbs N g base b)
      (fun g=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _) (fun _ _ h=>h.1) i 0 G
    have hEq (i : ℕ) : degreeAuxMass N i/degreeAuxMass N 0=sharedBFLp N i := by
      unfold sharedBFLp bflNoiseDensity degreeAuxMass; simp
    have hCap' := hCap i hi
    dsimp only at hCap'
    rw [degree_gate_density_physical_prefix,hEq] at hCap'
    have hC' : guardedHostMean T P (fun g=>degreeGatePhysicalCurvLimitAbs N g base b) i 0 G ≤ B :=
      hBase.trans ((hCurv i hi base b hb').trans (by exact hCap'))
    change guardedHostMean T P (fun g=>(1-b)*degreeGatePhysicalCurvLimitAbs N g base b) i 0 G≤B
    rw [guardedHostMean_mul]
    exact (mul_le_mul_of_nonneg_left hC' (sub_nonneg.mpr hb'.2)).trans
      (mul_le_of_le_one_left hB (by linarith only [hb'.1]))

#print axioms degree_gate_thin_actual_annealed_raw_rate
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
