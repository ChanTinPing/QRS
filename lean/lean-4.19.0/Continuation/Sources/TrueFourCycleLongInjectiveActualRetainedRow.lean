module

public import TrueFourCycleLongInjectiveActualWholeRowBudget
public import TrueFourCycleLongInjectiveActualPhaseNumbers
public import TrueFourCycleLongInjectiveActualUniformCellBillCoarse
public import TrueFourCycleLongInjectiveMiddleBandNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators Topology
noncomputable section

/-- Actual positive-common-history ordinary long retained band at a
literal accepted host. The graph is not averaged or replaced. The
outcome is uniform in roots, fixed mark dial and every larger depth.
This theorem does not include the zero-history root fork. -/
theorem eventually_longInjective_actual_retained_row
    {a v : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hV : 5*v<longInjectiveGamma)
    (hVG : longInjectiveSlack+4*v<3*longInjectiveGradGain/8)
    (hVS : v≤longInjectiveGradGain/32) :
    ∃ qMix : ℕ,∀ B L : ℕ,2*(qMix+1)≤L→
    ∀ᶠ N : ℕ in atTop,∀ i : ℕ,∀ G : Graph,
      t4ActualGood N a i G→sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G→
      G.Sublist (physicalCompleteGraph N)→
      let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
      ¬longInjectiveDegreeBad N z→
      let J := longInjectiveMiddleLogCut N 10
      L≤J ∧ ∃ q : ℕ,∀ d≥q+J+1,∀ (base : Offer) (e : CutEdge G)
        (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial : ℝ≥0∞) [Fact (dial≤1)],
        |2*(offShortActualOneOrientedRow N d B J J G base e hS dial.toReal-
            offShortActualOneOrientedRow N d B L J G base e hS dial.toReal)|≤
          (N:ℝ)^(-1/2+longInjectiveGradGain/2)*Real.sqrt (sharedBFLD N i) := by
  obtain ⟨qMix,hWheel⟩ := eventually_longInjective_actual_spectral_width ha haε
  refine ⟨qMix,?_⟩
  intro B L hL
  have hg : 0<longInjectiveGradGain := longInjective_exponents.1.trans longInjective_exponents.2.1
  have hJbig : ∀ᶠ N : ℕ in atTop,max B L≤longInjectiveMiddleLogCut N 10 := by
    let C := (36*Real.exp 2+10)/Real.log 2
    have hc : 0<C := by unfold C; exact div_pos (by positivity) (Real.log_pos (by norm_num))
    have hLog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hLog.eventually_ge_atTop (((max B L:ℕ):ℝ)/C)] with N hLog'
    have H : ((max B L:ℕ):ℝ)≤C*Real.log (N:ℝ) := by
      have HH := (div_le_iff₀ hc).mp hLog'
      simpa only [mul_comm] using HH
    exact_mod_cast H.trans (Nat.le_ceil _)
  filter_upwards [hWheel,hJbig,
    eventually_longInjective_actual_window_rate qMix 10 (by norm_num) v hv (by linarith),
    eventually_longInjective_common_window_bill qMix 10 v (by norm_num) hv (by linarith) hVG,
    eventually_longInjective_middle_scalar_window hv hV,
    longInjective_actual_finite_all_dials ha hv haε,
    eventually_longInjective_fixed_main_poly B L longInjectiveGradGain hg,
    eventually_longInjective_phase_root_budget longInjectiveGradGain hg,
    eventually_ge_atTop (12:ℕ)] with N hWheel hJbig hWindow hBill hScalar hDial hPoly hRoot hn
  intro i G hOld hSharp hSub z hDegree J
  obtain ⟨hi,hz,hStripe⟩ := (sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mp hSharp
  let h := sharedBFLD N i
  let S := degreeGateNormHorizon h
  let X := (N:ℝ)^v
  let Deg := (N:ℝ)*sharedBFLp N i
  let δ := longInjectiveDelta N i
  let ξ := longInjectiveLinkWindowError N i qMix J
  let Y := ((J:ℝ)+3)^2*δ
  let η := 20000*(J:ℝ)*X^3*δ
  let μ := 4*η+2*ξ+10*Y
  let α := (6*h/Deg)*degreeGateModelQ h 1
  have hJ1 : 1≤J := (by omega : 1≤L).trans ((le_max_right B L).trans hJbig)
  have hLJ : L≤J := (le_max_right B L).trans hJbig
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp := longInjective_density_pos hn hi
  have hDeg : 0<Deg := by unfold Deg; positivity
  obtain ⟨h₁,hN,hX,hSX,hδ0,hδSmall,hInv,hSmall⟩ := hScalar i hi
  have hh : 0<h := zero_lt_one.trans_le h₁
  have hS0 : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  obtain ⟨hδ,hD0,hD1,hBase,hJδ,hξU,_⟩ := hWindow i hi
  obtain ⟨hY,hη,hμ⟩ := hBill i hi
  have hξ0 : 0≤ξ := by
    unfold ξ longInjectiveLinkWindowError longInjectiveLinkBaseError
    have hd0 := hδ.1
    positivity
  have hμ0 : 0≤μ := by unfold μ η Y; positivity
  obtain ⟨hρ,hρq,hSpec⟩ := hWheel i hi G hOld
  have hLink := longInjective_actual_nominal_link_window N hn z hi hz hStripe hDegree qMix J
    _ hρ hδ.1 (hδ.2.trans (by norm_num)) hD0 hD1 hBase hξU hJδ hρq hSpec
  obtain ⟨q,hDials⟩ := hDial i G hOld hSharp X δ δ hX hSX le_rfl
    (hδ.2.trans (by norm_num)) le_rfl hInv hδ0 hSmall
  obtain ⟨hCal,hHit⟩ := longInjective_actual_clock_band_price h S δ X hh hS0 hδ.1 hX hSX hInv hSmall
  refine ⟨hLJ,q,?_⟩
  intro d hd base e hS dial hda
  letI : Fact (dial≤1) := hda
  have hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset := by
    intro f hf
    exact List.mem_toFinset.mpr (hSub.subset (List.mem_toFinset.mp hf))
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
  let ε := (N:ℝ)^(-10:ℝ)
  have hε : 0≤ε := Real.rpow_nonneg hn0.le _
  have hε1 : ε≤1 := by
    unfold ε
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hn1
      (show (-10:ℝ)≤0 by norm_num))
  have hα := longInjective_same_cut_phase_amplitude N i hn hi
  obtain ⟨hTailK,hTailJ,hTail⟩ := longInjective_actual_log_phase_tails N hn h h₁ hN 10 (by norm_num)
  have hCell (k : ℕ) (_ : k≤J) (hkB : B≤k) (a : ℕ) (_ : a≤J) (b : ℕ) (_ : b≤J)
      (hOut : L<a∨L<b) (hTot : k+1+a+b≤J) :
      let A := longInjectiveActualAllTypeShape N d k B L J a b G base e hS
      let P := longInjectiveSignedPhaseAtom S k a b
      |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z)-α*P|≤μ*|α*P| := by
    intro A P
    let u := (k+1:ℝ)*(δ+(k+3:ℝ)/h)
    let w := ξ+4*((a+b:ℝ)^2+(a+b:ℝ)*(k+3:ℝ))/h
    let gErr := 2*u+w*(1+2*u)
    obtain ⟨hgErr,htr,hRate⟩ := longInjective_actual_uniform_cell_bill_coarse J k a b
      hTot h X δ ξ hh hX hδ.1 hξ0 hInv hY hξU
    have hLong : 2*(qMix+1)≤a+b+1 := by rcases hOut with o|o <;> omega
    have hM := longInjective_actual_shape_price N d k B L J a b (qMix+1) hn z hi hz hStripe
      hComp base e hkB hTot (by omega) hOut (by omega) hLong hδ.1
      (by simpa [u,Nat.cast_add] using htr) ξ hξ0 hLink
    have hM' : |(A.card:ℝ)-longInjectivePhaseCountPrediction h Deg k a b|≤
      gErr*longInjectivePhaseCountPrediction h Deg k a b := by
      convert hM using 1; simp only [gErr,u,w,Nat.cast_add]; ring
    refine (longInjective_actual_cell_from_common_clock_bounds N d k B L J a b q G base e hS he
      hOut hd hJ1 hTot dial h Deg X δ gErr hh hDeg hX hδ.1 hgErr hη
      (fun τ j hj f Z hZ s hs=>
        ((hDials j hj τ dial).1 f Z hZ s hs).trans
          (mul_le_mul_of_nonneg_right hCal (Real.exp_nonneg _)))
      (fun τ j hj f t ht s hs=>((hDials j hj τ dial).2 f t ht s hs).trans hHit)
      hM').trans ?_
    rw [mul_assoc 10] at hRate
    exact mul_le_mul_of_nonneg_right hRate (abs_nonneg _)
  have hRow := longInjective_actual_whole_row_budget N d B L J G base e hS he hLJ
    (by omega) dial.toReal h Deg ε μ hh hDeg hε hε1 hμ0 hTailK hTailJ hCell
  let Main := S*(1+ε+(B:ℝ)*(1+2*S)^B)*(longInjectivePhaseBudget L S+6*ε)
  let Tail := (1/2:ℝ)^J*((2*S)*Real.exp (4*S))
  have hLog : S≤Real.log (N:ℝ) := by
    have H := Real.log_le_log (show 0<1+2*h by linarith)
      (show 1+2*h≤(N:ℝ)^2 by nlinarith only [hN,show (3:ℝ)≤N by exact_mod_cast
        (show 3≤N by omega)])
    rw [Real.log_pow] at H
    norm_num only [Nat.cast_ofNat] at H
    unfold S degreeGateNormHorizon
    linarith only [H]
  have hSU : S≤(N:ℝ)^(longInjectiveGradGain/32) := hSX.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 hVS)
  have hTail1 : Tail≤1 := by
    have hLogN : Real.log (N:ℝ)≤(N:ℝ) := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
    have hE4 : ε≤(N:ℝ)^(-4:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    refine hTail.trans ((mul_le_mul_of_nonneg_left hE4 (by positivity : 0≤2*S)).trans ?_)
    refine (mul_le_mul_of_nonneg_right (show 2*S≤2*(N:ℝ) by linarith [hLog.trans hLogN]) (Real.rpow_nonneg hn0.le (-4:ℝ))).trans ?_
    change 2*(N:ℝ)*(N:ℝ)^(-4:ℝ)≤1
    rw [show 2*(N:ℝ)*(N:ℝ)^(-4:ℝ)=2*((N:ℝ)^(-3:ℝ)) by
      calc
        _ = 2*((N:ℝ)^(1:ℝ)*(N:ℝ)^(-4:ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [←Real.rpow_add hn0]; norm_num]
    rw [Real.rpow_neg hn0.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    have H : (2:ℝ)≤(N:ℝ)^3 := by
      have hx : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
      exact hx.trans (le_self_pow₀ hn1 (by decide : (3:ℕ)≠0))
    rw [←div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr H
  exact hRow.trans (hRoot h S Main Tail μ α h₁ hS0 hSU (by unfold Main longInjectivePhaseBudget; positivity)
    (hPoly S ε hS0 hLog hε hε1) (by unfold Tail; positivity) hTail1 hμ0 hμ rfl hα.1 hα.2)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
