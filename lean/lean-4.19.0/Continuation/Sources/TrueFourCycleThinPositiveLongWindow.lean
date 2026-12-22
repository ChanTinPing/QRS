module

public import TrueFourCycleThinCommonDepthNativeSplit
public import TrueFourCycleThinOriginalBankScore
public import TrueFourCycleLongInjectiveFullZeroPositiveCells
public import TrueFourCycleLongInjectiveActualRetainedFilter
public import TrueFourCycleLongInjectiveAcceptedRetainedSchedule
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical ENNReal BigOperators Topology Interval
noncomputable section

/-- The canonical positive-history full-zero long cell, with the very
same retention test as the full original three-sector split. -/
def offThinNativePositiveLongSelection (N d L J : ℕ) (G : Graph)
    (base : Offer) (z : DegreeGateHostMarkedObject) : Prop :=
  (∃ he : z.1∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G),
    z∈longInjectiveZeroCellSet L
      (longInjectiveOriginalFullZeroBank N d G base z.1 z.2.2 he) .positiveLong) ∧
    degreeGateNativePositiveCount N d G z≤J

private theorem off_thin_retained_pos_long_roster_in_original (N d L J : ℕ)
    (G : Graph) (base : Offer) (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) :
    longInjectiveActualSelectedRootRoster N d 0 L J G base⊆offThinOriginalBank N d G := by
  intro z hz
  rw [longInjectiveActualSelectedRootRoster,dite_eq_left hS] at hz
  obtain ⟨e,_,hRoot⟩ := mem_biUnion.mp hz
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
  obtain ⟨τ,hτ,hType⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hRoot).1
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hType
  obtain ⟨heq,hτeq,_⟩ := longInjective_actual_oriented_root_type N d 0 J J k G base τ e hS he hk
  have hMark : z∈longInjectiveOriginalRootMarkBank N d G e.val τ :=
    (mem_filter.mp (mem_filter.mp hk).1).1
  exact (off_thin_original_bank_mem N d G z).mpr
    ⟨heq.symm ▸ e.property,hτeq.symm ▸ hτ,by simpa only [heq,hτeq] using hMark⟩

theorem off_thin_retained_pos_long_roster_eq (N d L J : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) (hJ : J≤2*d) :
    (offThinOriginalBank N d G).filter (offThinNativePositiveLongSelection N d L J G base)=
      longInjectiveActualSelectedRootRoster N d 0 L J G base := by
  have hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset :=
    fun e he=>List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he))
  have hS (f : CutEdge G) : f.val.1≤f.val.2 :=
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp f.property))).1.le
  have hSubset := off_thin_retained_pos_long_roster_in_original N d L J G base hComp hS
  ext z
  by_cases hz : z∈offThinOriginalBank N d G
  · obtain ⟨he,hτ,hMark⟩ := (off_thin_original_bank_mem N d G z).mp hz
    let e : CutEdge G := ⟨z.1,he⟩
    have hE : z.1∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
      mem_filter.mpr ⟨hComp he,List.mem_toFinset.mp he⟩
    have hRet := longInjective_actual_selected_root_filter N d 0 L J G base e hComp hS
    have hWide := longInjective_actual_selected_root_filter N d 0 L (2*d) G base e hComp hS
    have hEq := longInjective_actual_long_root_window_filter N d 0 L J (2*d) G base e hS hJ
    have hTime : z∈longInjectiveActualSelectedRootRoster N d 0 L J G base ↔
        z∈longInjectiveActualSelectedRootRoster N d 0 L (2*d) G base ∧
          degreeGateNativePositiveCount N d G z≤J := by
      calc
        _ ↔ z∈longInjectiveActualOrientedLongRootSet N d 0 L J G base e hS := by
          rw [←hRet]
          simp only [mem_filter,e,eq_self,and_true]
        _ ↔ _ := by
          rw [hEq,←hWide]
          simp only [mem_filter,e,eq_self,and_true]
    have hCell := longInjective_original_positive_long_exact N d L G base z.2.2 e hS hComp hτ z hMark
    rw [mem_filter,hTime]
    simp only [hz,true_and,offThinNativePositiveLongSelection]
    constructor
    · rintro ⟨⟨he',hm⟩,hSize⟩
      exact ⟨hCell.mp hm,hSize⟩
    · rintro ⟨hw,hSize⟩
      exact ⟨⟨hE,hCell.mpr hw⟩,hSize⟩
  · exact iff_of_false (fun h=>hz (Finset.mem_filter.mp h).1) (fun h=>hz (hSubset h))

theorem off_thin_retained_pos_long_host_readout (N d L J : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) (hJ : J≤2*d) :
    offThinNativeSignedSector N d G base
        (fun z=>decide (offThinNativePositiveLongSelection N d L J G base z)) true =
      ∫ b in (0:ℝ)..1,(1-b)*offNativeRetainedDialScore N d G
        (longInjectiveActualSelectedRootRoster N d 0 L J G base)
        (offShortReleaseActualGradient N base G) b := by
  rw [off_thin_original_bank_score,off_thin_retained_pos_long_roster_eq N d L J G base hG hJ]

def offThinNativePositiveLongHost (N d L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base
    (fun z=>decide (offThinNativePositiveLongSelection N d L (longInjectiveMiddleLogCut N 10) G base z)) true

def offThinNativePositiveLongPath (N L : ℕ) (depth : ℕ→ℕ) (base : Offer)
    (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈ordinaryThinBand N,
    offThinNativePositiveLongHost N (depth i) L
      (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w) base

private theorem off_thin_positive_long_retained_guard (r N i : ℕ) (G : Graph)
    (hg : offLongRootJointGuard r N i G) :
    longInjectiveAcceptedRetainedGuard offShortReleaseCutA N i G :=
  ⟨hg.1.2.2,hg.1.2.1,hg.2.1.1,hg.2.1.2⟩

/-- The per-host bound is uniform at each ordinary accepted index, so
it can be restricted to the original thin window before summation. -/
theorem off_thin_actual_positive_long_host_abs (r : ℕ) (base : Offer) :
    ∃ C>0,∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,
      ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ G,offLongRootJointGuard r N i G→
        ∀ d≥D N i,
          |offThinNativePositiveLongHost N d L G base|≤
            (12*C)*(N:ℝ)^(-(longInjectiveGradGain/2))*(1/Real.sqrt (sharedBFLD N i)) := by
  obtain ⟨C,hC,hGrad⟩ := off_long_root_sharp_actual_gradient
  let v := longInjectiveGradGain/128
  have hGain : 0<longInjectiveGradGain := longInjective_exponents.1.trans longInjective_exponents.2.1
  have hv : 0<v := div_pos hGain (by norm_num)
  have ha : 0<offShortReleaseCutA := by norm_num [offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hCut : offShortReleaseCutA/4≤2*sharedCutEta := by
    norm_num [offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hV : 5*v<longInjectiveGamma := by
    norm_num [v,longInjectiveGamma,longInjectiveGradGain,longInjectiveSlack,longInjectiveEta,
      terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hVG : longInjectiveSlack+4*v<3*longInjectiveGradGain/8 := by
    unfold v longInjectiveSlack
    linarith only [hGain]
  have hVS : v≤longInjectiveGradGain/32 := by unfold v; linarith only [hGain]
  obtain ⟨L₀,hRow⟩ := longInjective_actual_retained_schedule ha hCut hv hV hVG hVS 0
  refine ⟨C,hC,L₀,?_⟩
  intro L hL
  obtain ⟨D,hRoots⟩ := hRow L hL
  refine ⟨fun N i=>max (D N i) (longInjectiveMiddleLogCut N 10),?_⟩
  filter_upwards [hRoots,hGrad,eventually_ge_atTop (12:ℕ),eventually_longInjective_degree_numbers 1]
    with N hRoots hGrad hN hNumbers
  intro i hi G hg d hd
  let J := longInjectiveMiddleLogCut N 10
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  let A := longInjectiveActualSelectedRootRoster N d 0 L J G base
  let grad := offShortReleaseActualGradient N base G
  let X := (N:ℝ)
  let h := sharedBFLD N i
  let B := C*X^(1/2-longInjectiveGradGain)
  let R := X^(-1/2+longInjectiveGradGain/2)*Real.sqrt h
  let P := (12*C)*X^(-(longInjectiveGradGain/2))*(1/Real.sqrt h)
  have hJ : J≤2*d := by have H := (le_max_right (D N i) J).trans hd; omega
  have hg' := off_thin_positive_long_retained_guard r N i G hg
  obtain ⟨hiH,hz,hStripe⟩ := (sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mp hg'.2.2.1
  have hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset :=
    fun e he=>List.mem_toFinset.mpr (hg'.1.subset (List.mem_toFinset.mp he))
  have hXd : 0<X := by unfold X; exact_mod_cast (show 0<N by omega)
  have hh : 0<h := by
    have hp := longInjective_density_pos hN hiH
    dsimp only [h,sharedBFLD]
    positivity
  have hGB (e : Edge) (_ : e∈G) : |grad e|≤B := by
    have H := hGrad r i G hg.2.2 base e
    change |grad e|≤C*Real.sqrt X*X^(-longInjectiveGradGain) at H
    rw [Real.sqrt_eq_rpow,mul_assoc,←Real.rpow_add hXd,
      show (1/2:ℝ)+(-longInjectiveGradGain)=1/2-longInjectiveGradGain by ring] at H
    exact H
  have hCap (b : ℝ) (hb : b∈Set.Icc (0:ℝ) 1) :
      |offNativeRetainedDialScore N d G A grad b|≤P := by
    have H := longInjective_actual_retained_score_from_roots N d z hN hiH hz hStripe
      (hNumbers i hiH).1.2 A (longInjective_actual_selected_has_root N d 0 L J G base hComp)
      grad b B R (by unfold B; positivity) (by unfold R; positivity) hGB (by
        intro e he
        exact hRoots i G hg' d ((le_max_left _ _).trans hd) base ⟨e,List.mem_toFinset.mpr he⟩ b hb)
    refine H.trans_eq ?_
    change 12*B*R/h=P
    unfold B R P
    have hExpo : X^(1/2-longInjectiveGradGain)*X^(-1/2+longInjectiveGradGain/2)=
        X^(-(longInjectiveGradGain/2)) := by
      rw [←Real.rpow_add hXd]
      congr 1
      ring
    rw [show 12*(C*X^(1/2-longInjectiveGradGain))*(X^(-1/2+longInjectiveGradGain/2)*Real.sqrt h)=
      (12*C)*(X^(1/2-longInjectiveGradGain)*X^(-1/2+longInjectiveGradGain/2))*Real.sqrt h by ring,hExpo]
    have hRoot : Real.sqrt h / h = 1 / Real.sqrt h := by
      apply (div_eq_div_iff hh.ne' (Real.sqrt_pos.2 hh).ne').mpr
      rw [one_mul,Real.mul_self_sqrt hh.le]
    rw [mul_div_assoc,hRoot]
  unfold offThinNativePositiveLongHost
  rw [off_thin_retained_pos_long_host_readout N d L J G base hg'.1 hJ]
  let F (b : ℝ) := (1-b)*offNativeRetainedDialScore N d G A grad b
  change |∫ b in (0:ℝ)..1,F b|≤P
  have hF : Continuous F := by
    unfold F offNativeRetainedDialScore
    exact (continuous_const.sub continuous_id).mul ((continuous_const.mul
      (continuous_finsetSum _ fun w _=>continuous_const.mul
        (longInjective_native_mark_dial_continuous N d G 1 w))).div_const _)
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine (intervalIntegral.integral_mono_on (show (0:ℝ)≤1 by norm_num)
    (hF.abs.intervalIntegrable _ _) (intervalIntegrable_const (c:=P)) ?_).trans_eq (by simp)
  intro b hb
  unfold F
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  refine (mul_le_mul_of_nonneg_left (hCap b hb) (sub_nonneg.mpr hb.2)).trans ?_
  exact mul_le_of_le_one_left (by unfold P; positivity) (by linarith only [hb.1])

/-- The actual [.15,H) sum, at every common depth above its
deterministic floor, has an absolute vanishing bound on the original
joint release, stripe, and strong-gradient guard. -/
theorem off_thin_actual_positive_long_path_abs (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ ε : ℝ,0<ε→
      ∀ᶠ N : ℕ in atTop,∀ (depth : ℕ→ℕ),(∀ i,D N i≤depth i)→
        ∀ w : PrefixTrace (lowerCommonSteps N),
          traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w →
          |offThinNativePositiveLongPath N L depth base w|≤ε*(N:ℝ)^(3/2:ℝ) := by
  obtain ⟨C,hC,L₀,hBound⟩ := off_thin_actual_positive_long_host_abs r base
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨D,hBound⟩ := hBound L hL
  refine ⟨D,?_⟩
  intro ε hε
  let γ := longInjectiveGradGain/2
  let P (N : ℕ) := (12*C)*(N:ℝ)^(-γ)
  have hγ : 0<γ := div_pos (longInjective_exponents.1.trans longInjective_exponents.2.1) (by norm_num)
  have hP (N : ℕ) : 0≤P N := by unfold P; positivity
  have hLog := ((isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
  have hLim : Tendsto (fun N=>P N*Real.log (N:ℝ)) atTop (𝓝 0) := by
    have hEq : (fun N : ℕ=>(12*C)*(Real.log (N:ℝ)/(N:ℝ)^γ)) =ᶠ[atTop]
        (fun N=>P N*Real.log (N:ℝ)) := by
      filter_upwards [eventually_ge_atTop (12:ℕ)] with N hN
      have hN₀ : (0:ℝ)≤N := by positivity
      unfold P
      rw [Real.rpow_neg hN₀]
      ring
    have h := hLog.const_mul (12*C)
    rw [mul_zero] at h
    exact h.congr' hEq
  filter_upwards [hBound,eventually_ge_atTop (12:ℕ),hLim.eventually (eventually_le_nhds hε)]
    with N hBound hN hSmall
  intro depth hd w hw
  have hThin : ordinaryThinBand N⊆range (lowerCommonSteps N) :=
    fun i hi=>Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  unfold offThinNativePositiveLongPath
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i∈ordinaryThinBand N,P N*(1/Real.sqrt (sharedBFLD N i)) := by
      apply Finset.sum_le_sum
      intro i hi
      let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
      have hG : offLongRootJointGuard r N i G := by
        simpa only [G,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
          longInjective_accepted_stage_good _ 0 (physicalCompleteGraph N) w hw i (Finset.mem_Ico.mp hi).2.le
      exact hBound i hi G hG (depth i) (hd i)
    _ ≤ ∑ i∈range (lowerCommonSteps N),P N*(1/Real.sqrt (sharedBFLD N i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hThin (fun i _ _=>
        mul_nonneg (hP N) (one_div_nonneg.mpr (Real.sqrt_nonneg _)))
    _ ≤ (P N*Real.log (N:ℝ))*(N:ℝ)^(3/2:ℝ) := by
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (longInjective_accepted_harmonic N hN) (hP N)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (by positivity)

#print axioms off_thin_retained_pos_long_roster_eq
#print axioms off_thin_retained_pos_long_host_readout
#print axioms off_thin_actual_positive_long_host_abs
#print axioms off_thin_actual_positive_long_path_abs
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
