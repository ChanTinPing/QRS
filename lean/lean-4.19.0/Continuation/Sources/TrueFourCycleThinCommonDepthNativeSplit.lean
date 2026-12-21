module

public import TrueFourCycleThinNativeMiddleActualPath
public import TrueFourCycleLongInjectiveActualDeepProduction
public import TrueFourCycleThinJointDebitAssembly
public import TrueFourCycleSameMOrdinaryThinSignedPrefix
@[expose] public section

/-! Source only. Exact three-sector equality on the original thin
accepted path and a single pre-rank depth for all three components. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set Real MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology ENNReal Interval
noncomputable section

theorem off_thin_list_sum_const_zero {α : Type*} (L : List α) :
    (L.map (fun _=>(0:ℝ))).sum=0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

def offThinCurvatureDialFold (N : ℕ) (G : Graph) (K : Edge→ℝ)
    (F : Edge→Offer→ℝ→ℝ) (b : ℝ) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  let E := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  (∑ e∈E,K e*(∑ t∈T,F e t b))/(T.card:ℝ)

theorem off_thin_curvature_fold_add (N : ℕ) (G : Graph) (K : Edge→ℝ)
    (F A B : Edge→Offer→ℝ→ℝ) (b : ℝ)
    (h : ∀ e t,F e t b=A e t b+B e t b) :
    offThinCurvatureDialFold N G K F b=
      offThinCurvatureDialFold N G K A b+offThinCurvatureDialFold N G K B b := by
  simp only [offThinCurvatureDialFold,h,Finset.sum_add_distrib,mul_add,add_div]

private theorem off_thin_curvature_fold_continuous (N : ℕ) (G : Graph) (K : Edge→ℝ)
    (F : Edge→Offer→ℝ→ℝ) (hF : ∀ e t,Continuous (F e t)) :
    Continuous (offThinCurvatureDialFold N G K F) := by
  unfold offThinCurvatureDialFold
  exact (continuous_finset_sum _ (fun e _=>continuous_const.mul
    (continuous_finset_sum _ fun t _=>hF e t))).div_const _

theorem off_thin_curvature_integral_fold (N : ℕ)
    (G : Graph) (K : Edge→ℝ) (C : Edge→Offer→ℝ→ℝ) (hC : ∀ e t,Continuous (C e t))
    (hG : G.Sublist (physicalCompleteGraph N)) :
    let T := liveProposals (physicalCompleteOffers N) G
    (∑ e∈G.toFinset,K e*(∑ t∈T,∫ b in (0:ℝ)..1,(1-b)*C e t b))/(T.card:ℝ)=
      ∫ b in (0:ℝ)..1,(1-b)*offThinCurvatureDialFold N G K C b := by
  let T := liveProposals (physicalCompleteOffers N) G
  let E := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  let F (e : Edge) (t : Offer) (b : ℝ) := (1-b)*C e t b
  have hE : E=G.toFinset := by
    ext e
    constructor
    · intro he
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
    · intro he
      have H := List.mem_toFinset.mp he
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset H),H⟩
  have hCont (e : Edge) (t : Offer) : Continuous (F e t) :=
    (continuous_const.sub continuous_id).mul (hC e t)
  change (∑ e∈G.toFinset,K e*(∑ t∈T,∫ b in (0:ℝ)..1,F e t b))/(T.card:ℝ)=_
  rw [←hE]
  have hIntegral (e : Edge) :
      (∫ b in (0:ℝ)..1,(∑ t∈T,F e t b))=∑ t∈T,∫ b in (0:ℝ)..1,F e t b :=
    intervalIntegral.integral_finset_sum (fun t _=>(hCont e t).intervalIntegrable _ _)
  simp_rw [←hIntegral]
  simp_rw [←intervalIntegral.integral_const_mul]
  rw [←intervalIntegral.integral_finset_sum (fun e _=>
    (continuous_const.mul (continuous_finset_sum T (fun t _=>hCont e t))).intervalIntegrable _ _),
    ←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro b _
  unfold offThinCurvatureDialFold
  change (∑ e∈E,K e*(∑ t∈T,(1-b)*C e t b))/(T.card:ℝ)=
    (1-b)*((∑ e∈E,K e*(∑ t∈T,C e t b))/(T.card:ℝ))
  have hInner (e : Edge) :
      (∑ t∈T,(1-b)*C e t b)=(1-b)*(∑ t∈T,C e t b) :=
    (Finset.mul_sum T (fun t=>C e t b) (1-b)).symm
  have hSwap (e : Edge) (y : ℝ) : K e*((1-b)*y)=(1-b)*(K e*y) :=
    mul_left_comm (K e) (1-b) y
  simp_rw [hInner,hSwap]
  rw [←Finset.mul_sum E (fun e=>K e*(∑ t∈T,C e t b)) (1-b),mul_div_assoc]

private theorem off_thin_curvature_full_integral_fold (N d : ℕ)
    (G : Graph) (K : Edge→ℝ) (hG : G.Sublist (physicalCompleteGraph N)) :
    longInjectiveFiniteOrdinaryMean N d G K =
      ∫ b in (0:ℝ)..1,(1-b)*offThinCurvatureDialFold N G K
        (fun e t b=>degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none 1 t b) b :=
  off_thin_curvature_integral_fold N G K _ (fun _ _=>degree_gate_curv_continuous _ _ _) hG

def offThinNativeRetainedDial (N d J : ℕ) (G : Graph) (K : Edge→ℝ) (b : ℝ) : ℝ :=
  offThinCurvatureDialFold N G K (fun e t b=>degreeGateNativeCurvShort N d J G e t 1 b) b

theorem off_thin_native_retained_root_curv_readout (N d J : ℕ) (G : Graph) (e : Edge)
    (t : Offer) (b : ℝ) :
    degreeGateNativeCurvShort N d J G e t 1 b=
      2*∑ z∈(longInjectiveOriginalRootMarkBank N d G e t).filter
        (fun z=>degreeGateNativePositiveCount N d G z≤J),degreeGateNativeMarkedCoefficient N d G 1 b z :=
  rfl

private theorem off_thin_native_retained_dial_continuous (N d J : ℕ) (G : Graph) (K : Edge→ℝ) :
    Continuous (offThinNativeRetainedDial N d J G K) := by
  unfold offThinNativeRetainedDial
  apply off_thin_curvature_fold_continuous
  intro e t
  unfold degreeGateNativeCurvShort
  exact continuous_const.mul (continuous_finset_sum _ (fun z _=>
    longInjective_native_mark_dial_continuous N d G 1 z))

theorem off_thin_native_retained_host_eq_signed_bank (N d J : ℕ)
    (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinNativeSignedSector N d G base
      (fun z=>decide (degreeGateNativePositiveCount N d G z≤J)) true =
      ∫ b in (0:ℝ)..1,(1-b)*offThinNativeRetainedDial N d J G
        (offShortReleaseActualGradient N base G) b := by
  unfold offThinNativeSignedSector offThinNativeRetainedDial
  simp only [decide_eq_true_eq,←off_thin_native_retained_root_curv_readout N d J G]
  refine off_thin_curvature_integral_fold N G _ _ (fun e t=>?_) hG
  unfold degreeGateNativeCurvShort
  exact continuous_const.mul (continuous_finset_sum _ (fun z _=>
    longInjective_native_mark_dial_continuous N d G 1 z))

private theorem off_thin_native_curvature_dial_three (N d q J : ℕ) (G : Graph) (K : Edge→ℝ)
    (b : ℝ) (hd : q+J+1≤d) :
    offThinCurvatureDialFold N G K
      (fun e t b=>degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none 1 t b) b =
      offThinNativeRetainedDial N d J G K b+
        (offThinPhysicalMiddleDial N d q J G (fun _=>True) K b+
          longInjectiveActualDeepScore N d q G (fun _=>True) K b) := by
  let A (e : Edge) (t : Offer) (b : ℝ) := degreeGateNativeCurvShort N d J G e t 1 b
  let M (e : Edge) (t : Offer) (b : ℝ) := degreeGateNativeCurvMiddle N d q J G e t 1 b
  let D (e : Edge) (t : Offer) (b : ℝ) := degreeGateNativeCurvDeep N d q G e t 1 b
  have hM : offThinPhysicalMiddleDial N d q J G (fun _=>True) K b=
      offThinCurvatureDialFold N G K M b := by
    rw [off_thin_physical_middle_dial_eq_native_curvature]
    unfold offThinCurvatureDialFold
    simp only [Finset.mul_sum,M]
  have hD : longInjectiveActualDeepScore N d q G (fun _=>True) K b=
      offThinCurvatureDialFold N G K D b := by
    simp only [longInjectiveActualDeepScore,offThinCurvatureDialFold,D,
      longInjectivePhysicalSelectedDeep,degreeGateNativeCurvDeep,decide_true,Bool.and_true,
      decide_eq_true_eq]
  rw [hM,hD]
  unfold offThinNativeRetainedDial
  calc
    _ = offThinCurvatureDialFold N G K A b+
        offThinCurvatureDialFold N G K (fun e t b=>M e t b+D e t b) b := by
      apply off_thin_curvature_fold_add
      intro e t
      simpa only [A,M,D,add_assoc] using degree_gate_native_curv_three_sectors N d q J G e t 1 b hd
    _ = _ := by rw [off_thin_curvature_fold_add N G K (fun e t b=>M e t b+D e t b) M D b (fun _ _=>rfl)]

theorem off_thin_finite_native_mean_three (N d q J : ℕ) (G : Graph) (K : Edge→ℝ)
    (hG : G.Sublist (physicalCompleteGraph N)) (hd : q+J+1≤d) :
    longInjectiveFiniteOrdinaryMean N d G K =
      (∫ b in (0:ℝ)..1,(1-b)*offThinNativeRetainedDial N d J G K b)+
        ((∫ b in (0:ℝ)..1,(1-b)*offThinPhysicalMiddleDial N d q J G (fun _=>True) K b)+
          (∫ b in (0:ℝ)..1,(1-b)*longInjectiveActualDeepScore N d q G (fun _=>True) K b)) := by
  rw [off_thin_curvature_full_integral_fold N d G K hG]
  have hRet : IntervalIntegrable (fun b : ℝ=>(1-b)*offThinNativeRetainedDial N d J G K b) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (off_thin_native_retained_dial_continuous N d J G K)).intervalIntegrable _ _
  have hMid : IntervalIntegrable (fun b : ℝ=>(1-b)*
      offThinPhysicalMiddleDial N d q J G (fun _=>True) K b) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (off_thin_physical_middle_dial_continuous N d q J G _ K)).intervalIntegrable _ _
  have hDeep : IntervalIntegrable (fun b : ℝ=>(1-b)*
      longInjectiveActualDeepScore N d q G (fun _=>True) K b) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (longInjective_actual_deep_continuous N d q G _ K)).intervalIntegrable _ _
  rw [←intervalIntegral.integral_add hMid hDeep,←intervalIntegral.integral_add hRet (hMid.add hDeep)]
  apply intervalIntegral.integral_congr
  intro b _
  dsimp only
  rw [off_thin_native_curvature_dial_three N d q J G K b hd,mul_add,mul_add]

def offThinNativeFinitePath (N : ℕ) (d : ℕ→ℕ) (base : Offer)
    (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈ordinaryThinBand N,
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    longInjectiveFiniteOrdinaryMean N (d i) G (offShortReleaseActualGradient N base G)

def offThinNativeRetainedPath (N : ℕ) (d : ℕ→ℕ) (base : Offer)
    (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈ordinaryThinBand N,
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    ∫ b in (0:ℝ)..1,(1-b)*offThinNativeRetainedDial N (d i) (longInjectiveMiddleLogCut N 10) G
      (offShortReleaseActualGradient N base G) b

def offThinNativeDeepPath (N : ℕ) (q d : ℕ→ℕ) (base : Offer)
    (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈ordinaryThinBand N,
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    ∫ b in (0:ℝ)..1,(1-b)*longInjectiveActualDeepScore N (d i) (q i) G
      (fun _=>True) (offShortReleaseActualGradient N base G) b

theorem off_thin_finite_native_path_three (N r : ℕ) (q d : ℕ→ℕ) (base : Offer)
    (w : PrefixTrace (lowerCommonSteps N))
    (hw : traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w)
    (hDepth : ∀ i,q i+longInjectiveMiddleLogCut N 10+1≤d i) :
    offThinNativeFinitePath N d base w=
      offThinNativeRetainedPath N d base w+
        (offThinNativeMiddlePath N q d base (fun _ _ _=>True) w+offThinNativeDeepPath N q d base w) := by
  unfold offThinNativeFinitePath offThinNativeRetainedPath offThinNativeMiddlePath offThinNativeDeepPath
  simp only [ordinaryThinBand,ordinaryQuarterJoin]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
  have hAt : offLongRootJointGuard r N i G := by
    simpa only [G,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
      longInjective_accepted_stage_good _ 0 (physicalCompleteGraph N) w hw i (Finset.mem_Ico.mp hi).2.le
  exact off_thin_finite_native_mean_three N (d i) (q i) (longInjectiveMiddleLogCut N 10)
    G (offShortReleaseActualGradient N base G) hAt.1.2.2 (hDepth i)

theorem off_thin_native_deep_path_eq_masked_archive (N : ℕ) (q d : ℕ→ℕ) (base : Offer)
    (w : PrefixTrace (lowerCommonSteps N)) :
    offThinNativeDeepPath N q d base w=
      longInjectiveAcceptedDeepIntegral N w d q (fun i _ _=>ordinaryQuarterJoin N≤ i)
        (fun _ G=>offShortReleaseActualGradient N base G) := by
  let g (i : ℕ) := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
  let I (i : ℕ) := ∫ b in (0:ℝ)..1,(1-b)*longInjectiveActualDeepScore N (d i) (q i) (g i)
    (fun _=>True) (offShortReleaseActualGradient N base (g i)) b
  have hPoint (i : ℕ) :
      (∫ b in (0:ℝ)..1,(1-b)*longInjectiveActualDeepScore N (d i) (q i) (g i)
          (fun _=>ordinaryQuarterJoin N≤ i) (offShortReleaseActualGradient N base (g i)) b)=
        if ordinaryQuarterJoin N≤ i then I i else 0 := by
    by_cases hi : ordinaryQuarterJoin N≤ i
    · simp only [hi,if_true,I]
    · simp [hi,longInjectiveActualDeepScore,longInjectivePhysicalSelectedDeep,off_thin_list_sum_const_zero]
  unfold offThinNativeDeepPath longInjectiveAcceptedDeepIntegral
  simp only [←off_thin_native_middle_prefix_host_eq (lowerCommonSteps N)]
  change (∑ i∈ordinaryThinBand N,I i)=
    ∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,(1-b)*
      longInjectiveActualDeepScore N (d i) (q i) (g i)
        (fun _=>ordinaryQuarterJoin N≤ i) (offShortReleaseActualGradient N base (g i)) b
  simp_rw [hPoint]
  rw [←Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _=>rfl)
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,ordinaryThinBand,Finset.mem_Ico,and_comm]

theorem off_thin_nominal_joint_live_gradient (r : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i G,offLongRootJointGuard r N i G →
      G.Sublist (physicalCompleteGraph N) ∧ (liveProposals (physicalCompleteOffers N) G).Nonempty ∧
      ∀ e∈G,|offShortReleaseActualGradient N base G e|≤(N:ℝ) := by
  obtain ⟨C,hC,hGrad⟩ := off_long_root_sharp_actual_gradient
  let β := longInjectiveGradGain
  have hβ : 0<β := by
    unfold β longInjectiveGradGain
    exact div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hGap : 1/2-β<(1:ℝ) := by linarith only [hβ]
  have ha : 0<offShortReleaseCutA := by norm_num [offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  filter_upwards [hGrad,eventual_const_rpow_absorption (c:=C) hGap,eventually_ge_atTop (12:ℕ)]
    with N hGrad hPower hN
  intro i G hg
  refine ⟨hg.1.2.2,degree_gate_t4_good_nonempty N hN offShortReleaseCutA ha i G hg.1.2.1,?_⟩
  intro e he
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have H := hGrad r i G hg.2.2 base e
  change |offShortReleaseActualGradient N base G e|≤C*Real.sqrt (N:ℝ)*(N:ℝ)^(-β) at H
  rw [Real.sqrt_eq_rpow,mul_assoc,←Real.rpow_add hN0,show (1/2:ℝ)+(-β)=1/2-β by ring] at H
  exact H.trans (hPower.trans_eq (Real.rpow_one _))

/-- The retained owners can set a single arbitrary lower depth
schedule. Above it the original chronological drift is the retained
native path up to one explicit vanishing error on the joint guard. -/
theorem off_thin_common_depth_native_reduction (r L : ℕ) (base : Offer)
    (D₀ : ℕ→ℕ→ℕ) :
    ∃ q d : ℕ→ℕ→ℕ,
      (∀ N i,D₀ N i≤d N i) ∧
      (∀ N i,q N i+longInjectiveMiddleLogCut N 10+1≤d N i) ∧
      ∀ᶠ N : ℕ in atTop,∀ (w : PrefixTrace (lowerCommonSteps N)),
        traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w →
        |ordinaryNativeThinSignedPrefixSum N base w-offThinNativeRetainedPath N (d N) base w|≤
          (N:ℝ)^(-1:ℝ)+97*(N:ℝ)^(-4:ℝ) := by
  let Ready (N : ℕ) (Q : ℕ→ℕ) : Prop :=
    ∀ q : ℕ→ℕ,(∀ i,Q i≤q i) →
      ∀ (d : ℕ→ℕ) (S : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
        (w : PrefixTrace (lowerCommonSteps N)),
        traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w →
        |offThinNativeMiddlePath N q d base S w|≤96*(N:ℝ)^(-4:ℝ)
  have hMidReady : ∀ᶠ N : ℕ in atTop,∃ Q,Ready N Q :=
    off_thin_actual_middle_selected_joint_path_bound r L base
  let q (N i : ℕ) :=
    if h : ∃ Q,Ready N Q then Classical.choose h i else 0
  let deep (N : ℕ) (hN : 12≤N) := longInjective_actual_accepted_deep_tail N hN base (q N) 4
  let Ddeep (N i : ℕ) :=
    if hN : 12≤N then Classical.choose (deep N hN) i else 0
  let floor (N i : ℕ) := max (D₀ N i)
    (max (q N i+longInjectiveMiddleLogCut N 10+1) (Ddeep N i))
  obtain ⟨d,hDepth,hApprox⟩ := off_thin_choose_actual_common_depth base floor
  have hCommon (N i : ℕ) : q N i+longInjectiveMiddleLogCut N 10+1≤d N i :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hDepth N i))
  refine ⟨q,d,fun N i=>(le_max_left _ _).trans (hDepth N i),hCommon,?_⟩
  filter_upwards [hMidReady,off_thin_nominal_joint_live_gradient r base,
    eventually_ge_atTop (12:ℕ)] with N hMidReady hLive hN
  intro w hw
  let grad (_ : ℕ) (G : Graph) := offShortReleaseActualGradient N base G
  let X := (N:ℝ)
  let A := ordinaryNativeThinSignedPrefixSum N base w
  let F := offThinNativeFinitePath N (d N) base w
  let R := offThinNativeRetainedPath N (d N) base w
  let M := offThinNativeMiddlePath N (q N) (d N) base (fun _ _ _=>True) w
  let E := offThinNativeDeepPath N (q N) (d N) base w
  have hExact : F=R+(M+E) := off_thin_finite_native_path_three N r (q N) (d N) base w hw (hCommon N)
  have hMid : |M|≤96*X^(-4:ℝ) := by
    refine (Classical.choose_spec hMidReady) (q N) ?_ (d N) (fun _ _ _=>True) w hw
    intro i
    simpa only [q,dif_pos hMidReady] using (le_refl (Classical.choose hMidReady i))
  have hw' : traceGood (fun i G=>G.Sublist (physicalCompleteGraph N) ∧
      (liveProposals (physicalCompleteOffers N) G).Nonempty ∧ ∀ e∈G,|grad i G e|≤X)
      0 (physicalCompleteGraph N) w :=
    traceGood_pointwise_mono hLive (lowerCommonSteps N) 0 (physicalCompleteGraph N) w hw
  have hDeep : |E|≤X^(-4:ℝ) := by
    unfold E
    rw [off_thin_native_deep_path_eq_masked_archive]
    refine (Classical.choose_spec (deep N hN)) w grad hw' (d N) (fun i=>?_)
      (fun i _ _=>ordinaryQuarterJoin N≤ i)
    have H : Ddeep N i≤d N i :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hDepth N i))
    simpa only [Ddeep,dif_pos hN] using H
  have hClose : |F-A|≤X^(-1:ℝ) := by
    unfold F A offThinNativeFinitePath ordinaryNativeThinSignedPrefixSum
    rw [←Finset.sum_sub_distrib]
    have hN0 : 0<X := by unfold X; exact_mod_cast (show 0<N by omega)
    have hCard : ((ordinaryThinBand N).card:ℝ)≤X^2 := by
      have H : (ordinaryThinBand N).card≤lowerCommonSteps N := by
        unfold ordinaryThinBand
        rw [Nat.card_Ico]
        exact Nat.sub_le _ _
      have H' := H.trans (longInjective_actual_shared_steps_le_square N hN)
      unfold X
      exact_mod_cast H'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i∈ordinaryThinBand N,offThinApproxError N := by
        apply Finset.sum_le_sum
        intro i hi
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
        have hAt : offLongRootJointGuard r N i G := by
          simpa only [G,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
            longInjective_accepted_stage_good _ 0 (physicalCompleteGraph N) w hw i (Finset.mem_Ico.mp hi).2.le
        exact hApprox N i G (hLive i G hAt).1 (hLive i G hAt).2.1
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hError : offThinApproxError N≤X^(-3:ℝ) := by
          unfold offThinApproxError
          exact Real.rpow_le_rpow_of_nonpos hN0 (by unfold X; linarith) (by norm_num)
        refine (mul_le_mul hCard hError (by unfold offThinApproxError; positivity) (by positivity)).trans_eq ?_
        rw [←Real.rpow_natCast X 2,←Real.rpow_add hN0]
        norm_num
  change |A-R|≤X^(-1:ℝ)+97*X^(-4:ℝ)
  rw [show A-R=(A-F)+(M+E) by rw [hExact]; ring]
  have H := abs_add_le (A-F) (M+E)
  rw [abs_sub_comm A F] at H
  linarith only [H,abs_add_le M E,hClose,hMid,hDeep]

/-- A prechosen retained depth floor remains available when the
approximation is stated at the native terminal normalization. -/
theorem off_thin_common_depth_native_approximation (r L : ℕ) (base : Offer)
    (D₀ : ℕ→ℕ→ℕ) :
    ∃ q d : ℕ→ℕ→ℕ,
      (∀ N i,D₀ N i≤d N i) ∧
      (∀ N i,q N i+longInjectiveMiddleLogCut N 10+1≤d N i) ∧
      ∀ ε : ℝ,0<ε→
        ∀ᶠ N : ℕ in atTop,∀ (w : PrefixTrace (lowerCommonSteps N)),
          traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w →
          |ordinaryNativeThinSignedPrefixSum N base w-offThinNativeRetainedPath N (d N) base w|≤
            ε*(N:ℝ)^(3/2:ℝ) := by
  obtain ⟨q,d,hD,hCommon,hPay⟩ := off_thin_common_depth_native_reduction r L base D₀
  refine ⟨q,d,hD,hCommon,?_⟩
  intro ε hε
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp hCast
  have h₄ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4)).comp hCast).const_mul (97:ℝ)
  have hLim : Tendsto (fun N : ℕ=>(N:ℝ)^(-1:ℝ)+97*(N:ℝ)^(-4:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using h₁.add h₄
  filter_upwards [hPay,hLim.eventually (eventually_le_nhds hε),eventually_ge_atTop (1:ℕ)]
    with N hPay hSmall hN
  intro w hw
  have hX : 1≤(N:ℝ)^(3/2:ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  exact ((hPay w hw).trans hSmall).trans (le_mul_of_one_le_right hε.le hX)

#print axioms off_thin_finite_native_mean_three
#print axioms off_thin_finite_native_path_three
#print axioms off_thin_common_depth_native_reduction
#print axioms off_thin_common_depth_native_approximation
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
