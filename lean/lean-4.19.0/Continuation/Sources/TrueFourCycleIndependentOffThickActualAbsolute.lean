module

public import TrueFourCycleIndependentOffThickActualDebit
public import TrueFourCycleSameMOrdinaryDebitBands
@[expose] public section

/-! Source only. The thick Gram estimate bounds the absolute value of
the original mean signed drift, after the per-host physical sum. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

theorem off_thick_exact_generator_absolute
    (N i : ℕ) (G : Graph) (base : Offer) (q₀ B U : ℝ)
    (hNo : G.Nodup) (hSub : ∀ e∈G,e∈physicalCompleteGraph N)
    (hGeo : ∀ e∈G,e.1<e.2 ∧ e.2<N) (hB : 0≤B)
    (hRaw : ∀ e∈G.toFinset,|degreeGatePhysicalRawDrift N G base e|≤B)
    (hGrad : (∑ e∈G.toFinset,|ordinaryPhysicalGradient N base q₀ G e|)≤U) :
    |ordinaryNativeSignedLinearDrift N base q₀ i G|≤
      B*U/((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let grad := ordinaryPhysicalGradient N base q₀ G
  have hOne : ordinaryLiveMean (physicalCompleteOffers N)
      (fun _ S t=>ordinaryPrivateLinearJump N base q₀ S t) i G =
      (∑ e∈G.toFinset,grad e*degreeGatePhysicalRawDrift N G base e)/(T.card:ℝ) := by
    have h := ordinary_private_linear_physical_curvature N base q₀ G hNo hSub hGeo
    change ordinaryLiveMean (physicalCompleteOffers N)
      (fun _ S t=>ordinaryPrivateLinearJump N base q₀ S t) i G = _
    rw [show ordinaryLiveMean (physicalCompleteOffers N)
      (fun _ S t=>ordinaryPrivateLinearJump N base q₀ S t) i G =
      ordinaryLiveMean (physicalCompleteOffers N)
        (fun _ S t=>ordinaryPrivateLinearJump N base q₀ S t) 0 G by rfl, h]
    congr 1
    apply sum_congr rfl
    intro e he
    have he' : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr (hSub e (List.mem_toFinset.mp he)),List.mem_toFinset.mp he⟩
    have hd := degree_gate_exact_physical_drift N G base e he' hNo
    change degreeGatePhysicalRawDrift N G base e = _ at hd
    rw [hd]
  have hM : (0:ℝ)≤T.card := by positivity
  unfold ordinaryNativeSignedLinearDrift
  rw [hOne,abs_div,abs_of_nonneg hM]
  apply div_le_div_of_nonneg_right _ hM
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e∈G.toFinset,B* |grad e| := by
      apply sum_le_sum
      intro e he
      rw [abs_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hRaw e he) (abs_nonneg _)
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hGrad hB

/-- The actual scalar price controls either sign of the thick signed drift. -/
theorem off_thick_actual_absolute_price {a v : ℝ}
    (ha : 0<a) (haη : a/4≤2*sharedCutEta) (hv : 0<v) (hvη : v≤canonicalBFLGamma/10000)
    (r : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i<actualCut (3/20:ℝ) N,∀ G,offThickPhysicalGuard N r a i G →
      ∀ base,|ordinaryNativeSignedLinearDrift N base (nativeDegreeScale N/(N:ℝ)) i G|≤
        offThickActualDebitPrice N i v := by
  filter_upwards [off_thick_actual_gradient_scale ha haη,
    degree_gate_proved_actual_pointwise_raw_rate ha haη hv hvη r,
    eventually_longInjective_actual_window_rate 0 10 (by norm_num) offLongRootV
      (by norm_num [offLongRootV,longInjectiveGradGain,terminalUniformDegreeExponent,
        terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM])
      (by norm_num [offLongRootV,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,
        longInjectiveSlack,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]),
    eventually_ge_atTop (12:ℕ)] with N hGrad hRaw hδ hN
  intro i hi G hg base
  let T := liveProposals (physicalCompleteOffers N) G
  let h := sharedBFLD N i
  let p := sharedBFLp N i
  let m := (G.toFinset.card:ℝ)
  have hStrong := hg.1
  have hSharp := hg.2.1
  have hiH : i≤lowerCommonSteps N := hSharp.1
  have hN1n : 1≤N := by omega
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN2 : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
  have hi₀ : i<lowerCommonSteps N :=
    hi.trans_le (degree_gate_actualCut_antitone_exponent N hN1n (by norm_num [sharedCutEta] : sharedCutEta≤3/20))
  have hEarly : i<nativeDegreeGridEarly N :=
    hi.trans_le (degree_gate_actualCut_antitone_exponent N hN1n (by norm_num : (1/7:ℝ)≤3/20))
  have hRaw' : ∀ e∈G.toFinset,
      |degreeGatePhysicalRawDrift N G base e|≤(N:ℝ)^(1000*v)*(√h)⁻¹ := by
    intro e he
    simpa only [ite_eq_left hEarly,mul_one] using hRaw i hi₀ G hStrong base e he
  obtain ⟨hNo,_,hGeo⟩ := complete_accepted_geometry hStrong.1.1.1.2.1
  have hSub (e : Edge) (he : e∈G) : e∈physicalCompleteGraph N :=
    Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr (hGeo e he))
  have hHalf := (hδ i hiH).1.2
  have hLive : m*h/6≤(T.card:ℝ) := off_thick_sharp_live_lower N hN i G hSharp hHalf
  have hp := longInjective_density_pos hN hiH
  have hh : 0<h := by unfold h sharedBFLD; exact mul_pos hN0 (pow_pos hp _)
  have hRows := sharedBFL_state_live hN (by norm_num [canonicalBFLM]) (by norm_num [canonicalBFLM]) hSharp
  have hmEq : m=((N:ℝ)*((N:ℝ)-1)/2)*p := by
    have hM : 0<(N.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2≤N)
    change (G.toFinset.card:ℝ)=((N:ℝ)*((N:ℝ)-1)/2)*p
    unfold p sharedBFLp bflNoiseDensity
    rw [←Nat.cast_choose_two,hRows.2.1]
    field_simp [hM.ne']
  have hmLo : (N:ℝ)^2*p/4≤ m := by
    rw [hmEq]
    have hNmp : 0≤(N:ℝ)*p*((N:ℝ)-2) :=
      mul_nonneg (mul_nonneg hN0.le hp.le) (sub_nonneg.mpr hN2)
    nlinarith only [hNmp]
  have hDen : (N:ℝ)^2*p*h/24≤(T.card:ℝ) := by
    refine le_trans ?_ hLive
    have H := mul_le_mul_of_nonneg_right hmLo (show 0≤h/6 by positivity)
    nlinarith only [H]
  have hGen := off_thick_exact_generator_absolute N i G base (nativeDegreeScale N/(N:ℝ))
    ((N:ℝ)^(1000*v)*(√h)⁻¹) (1000*(N:ℝ)^(2+1/500:ℝ)/h^(1/4:ℝ))
    hNo hSub hGeo (by positivity) hRaw' (hGrad r i G hg base)
  refine hGen.trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (show 0<(N:ℝ)^2*p*h/24 by positivity) hDen).trans_eq ?_
  have hEq : √h=√(N:ℝ)*p := by
    change √((N:ℝ)*p^2)=_
    rw [Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le]
  have hNp : (N:ℝ)^(3/2:ℝ)*√(N:ℝ)=(N:ℝ)^2 := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hN0,
      show (3/2:ℝ)+1/2=(2:ℕ) by norm_num,Real.rpow_natCast]
  have hP : (N:ℝ)^2*p*h/24=(N:ℝ)^(3/2:ℝ)*h*√h/24 := by
    rw [hEq,←hNp]
    ring
  rw [hP]
  unfold offThickActualDebitPrice
  change (N:ℝ)^(1000*v)*(√h)⁻¹*(1000*(N:ℝ)^(2+1/500:ℝ)/h^(1/4:ℝ))/
    ((N:ℝ)^(3/2:ℝ)*h*√h/24)=_
  rw [Real.sqrt_eq_rpow]
  have hNpow : (N:ℝ)^(1000*v)*(N:ℝ)^(2+1/500:ℝ)=
      (N:ℝ)^(1/2+1/500+1000*v)*(N:ℝ)^(3/2:ℝ) := by
    rw [←Real.rpow_add hN0,←Real.rpow_add hN0]; congr 1; ring
  have hhpow : h^(1/2:ℝ)*h^(1/4:ℝ)*h*h^(1/2:ℝ)=h^(9/4:ℝ) := by
    calc
      _ = h^(1/2:ℝ)*h^(1/4:ℝ)*h^(1:ℝ)*h^(1/2:ℝ) := by simp only [Real.rpow_one]
      _ = _ := by
        rw [←Real.rpow_add hh,←Real.rpow_add hh,←Real.rpow_add hh]
        norm_num
  calc
    _ = 24000*((N:ℝ)^(1000*v)*(N:ℝ)^(2+1/500:ℝ))/
        ((N:ℝ)^(3/2:ℝ)*(h^(1/2:ℝ)*h^(1/4:ℝ)*h*h^(1/2:ℝ))) := by
      field_simp [(Real.rpow_pos_of_pos hh (1/2:ℝ)).ne',
        (Real.rpow_pos_of_pos hh (1/4:ℝ)).ne',(Real.rpow_pos_of_pos hN0 (3/2:ℝ)).ne',hh.ne']; ring
    _ = _ := by
      rw [hNpow,hhpow]
      field_simp [(Real.rpow_pos_of_pos hN0 (3/2:ℝ)).ne',
        (Real.rpow_pos_of_pos hh (9/4:ℝ)).ne']
      ring_nf
      exact (mul_inv_cancel₀ (show h^(9/4:ℝ) ≠ 0 from (Real.rpow_pos_of_pos hh _).ne')).symm

#print axioms off_thick_exact_generator_absolute
#print axioms off_thick_actual_absolute_price

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
