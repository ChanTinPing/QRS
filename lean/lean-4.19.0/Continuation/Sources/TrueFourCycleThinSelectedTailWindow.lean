module

public import TrueFourCycleThinCommonDepthNativeSplit
public import TrueFourCycleLongInjectiveActualTimePartition
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators Topology Interval
noncomputable section

def offThinNativeSelectedAbove (N d J : ℕ) (G : Graph)
    (P : DegreeGateHostMarkedObject→Prop) (z : DegreeGateHostMarkedObject) : Prop :=
  P z ∧ J<degreeGateNativePositiveCount N d G z

private def offThinSelectedAboveCurv (N d J : ℕ) (G : Graph)
    (P : DegreeGateHostMarkedObject→Prop) (e : Edge) (t : Offer) (b : ℝ) : ℝ :=
  2*∑ z∈(longInjectiveOriginalRootMarkBank N d G e t).filter (offThinNativeSelectedAbove N d J G P),
    degreeGateNativeMarkedCoefficient N d G 1 b z

private def offThinSelectedMiddleCurv (N d q J : ℕ) (G : Graph)
    (P : DegreeGateHostMarkedObject→Prop) (e : Edge) (t : Offer) (b : ℝ) : ℝ :=
  2*∑ z∈offThinNativeMiddleSelection N d q J G e t P,degreeGateNativeMarkedCoefficient N d G 1 b z

private theorem off_thin_selected_above_root_split (N d q J : ℕ) (G : Graph)
    (P : DegreeGateHostMarkedObject→Prop) (e : Edge) (t : Offer) (b : ℝ) :
    offThinSelectedAboveCurv N d J G P e t b=
      offThinSelectedMiddleCurv N d q J G P e t b+
        longInjectivePhysicalSelectedDeep N d q G e t (offThinNativeSelectedAbove N d J G P) b := by
  let W := (degreeGatePhysicalRootMarks N d G e t).map
    (fun z=>((e,(z.1.1.1,z.2.1.1.1),t):DegreeGateHostMarkedObject))
  let F := degreeGateNativeMarkedCoefficient N d G 1 b
  let M := DegreeGateMiddleMark N d q J G
  let D := DegreeGateDeepMark d q
  let A := offThinNativeSelectedAbove N d J G P
  have hDeep : longInjectivePhysicalSelectedDeep N d q G e t A b=
      2*∑ z∈W.toFinset.filter (fun z=>D z ∧ A z),F z := by
    have hW : W.Nodup := degree_gate_physical_mark_objects_nodup N d G e t
    rw [Finset.sum_filter,List.sum_toFinset _ hW]
    simp only [W,longInjectivePhysicalSelectedDeep,List.map_map,Function.comp_def,
      Bool.and_eq_true,decide_eq_true_eq,D,F]
  have hMid : offThinSelectedMiddleCurv N d q J G P e t b=
      2*∑ z∈W.toFinset.filter (fun z=>M z ∧ P z),F z := by
    unfold offThinSelectedMiddleCurv offThinNativeMiddleSelection degreeGatePhysicalMiddleMarkObjects
    rw [Finset.filter_filter]
  change (2*∑ z∈W.toFinset.filter A,F z)=_
  rw [hMid,hDeep,←mul_add]
  congr 1
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : A z
  · have hLong : J<degreeGateNativePositiveCount N d G z := hz.2
    rcases (longInjective_native_middle_deep_exact N d q J G z).1 hLong with hm|hd
    · have hND : ¬D z := longInjective_native_middle_deep_disjoint N d q J G z hm
      have hMP : M z ∧ P z := ⟨hm,hz.1⟩
      simp only [hz,hMP,hND,true_and,false_and,if_true,if_false,add_zero]
    · have hNM : ¬M z := fun hm=>longInjective_native_middle_deep_disjoint N d q J G z hm hd.2
      have hD : D z := hd.2
      simp only [hz,hNM,hD,true_and,false_and,if_true,if_false,zero_add]
  · have hNM : ¬(M z ∧ P z) := fun h=>hz ⟨h.2,h.1.1⟩
    have hND : ¬(D z ∧ A z) := fun h=>hz h.2
    simp only [hz,hNM,hND,and_false,if_false,add_zero]

theorem off_thin_native_selected_tail_host_split (N d q J : ℕ) (G : Graph) (base : Offer)
    (P : DegreeGateHostMarkedObject→Prop) (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinNativeSignedSector N d G base (fun z=>decide (offThinNativeSelectedAbove N d J G P z)) true=
      (∫ b in (0:ℝ)..1,(1-b)*offThinPhysicalMiddleDial N d q J G P
        (offShortReleaseActualGradient N base G) b)+
      (∫ b in (0:ℝ)..1,(1-b)*longInjectiveActualDeepScore N d q G
        (offThinNativeSelectedAbove N d J G P) (offShortReleaseActualGradient N base G) b) := by
  let K := offShortReleaseActualGradient N base G
  let A := offThinSelectedAboveCurv N d J G P
  let M := offThinSelectedMiddleCurv N d q J G P
  let D (e : Edge) (t : Offer) (b : ℝ) := longInjectivePhysicalSelectedDeep N d q G e t
    (offThinNativeSelectedAbove N d J G P) b
  have hA (e : Edge) (t : Offer) : Continuous (A e t) :=
    continuous_const.mul (continuous_finset_sum _ (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z))
  have hMid (b : ℝ) : offThinCurvatureDialFold N G K M b=offThinPhysicalMiddleDial N d q J G P K b := by
    simp only [offThinCurvatureDialFold,offThinPhysicalMiddleDial,M,offThinSelectedMiddleCurv,Finset.mul_sum]
  have hDeep (b : ℝ) : offThinCurvatureDialFold N G K D b=
      longInjectiveActualDeepScore N d q G (offThinNativeSelectedAbove N d J G P) K b := rfl
  have hDial (b : ℝ) := off_thin_curvature_fold_add N G K A M D b
    (off_thin_selected_above_root_split N d q J G P · · b)
  simp only [hMid,hDeep] at hDial
  unfold offThinNativeSignedSector
  simp only [decide_eq_true_eq]
  change (∑ e∈G.toFinset,K e*(∑ t∈liveProposals (physicalCompleteOffers N) G,
    ∫ b in (0:ℝ)..1,(1-b)*A e t b))/((liveProposals (physicalCompleteOffers N) G).card:ℝ)=_
  rw [off_thin_curvature_integral_fold N G K A hA hG]
  have hM : IntervalIntegrable (fun b : ℝ=>(1-b)*offThinPhysicalMiddleDial N d q J G P K b) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (off_thin_physical_middle_dial_continuous N d q J G P K)).intervalIntegrable _ _
  have hD : IntervalIntegrable (fun b : ℝ=>(1-b)*longInjectiveActualDeepScore N d q G
      (offThinNativeSelectedAbove N d J G P) K b) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (longInjective_actual_deep_continuous N d q G _ K)).intervalIntegrable _ _
  rw [←intervalIntegral.integral_add hM hD]
  apply intervalIntegral.integral_congr
  intro b _
  dsimp only
  rw [hDial b,mul_add]

def offThinNativeSelectedTailPath (N : ℕ) (depth : ℕ→ℕ) (base : Offer)
    (P : ℕ→Graph→DegreeGateHostMarkedObject→Prop) (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈ordinaryThinBand N,
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    offThinNativeSignedSector N (depth i) G base
      (fun z=>decide (offThinNativeSelectedAbove N (depth i) (longInjectiveMiddleLogCut N 10) G (P i G) z)) true

def offThinNativeSelectedDeepMask (N : ℕ) (depth : ℕ→ℕ)
    (P : ℕ→Graph→DegreeGateHostMarkedObject→Prop) (i : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject) : Prop :=
  ordinaryQuarterJoin N≤ i ∧ offThinNativeSelectedAbove N (depth i) (longInjectiveMiddleLogCut N 10) G (P i G) z

theorem off_thin_native_selected_tail_path_split (r N : ℕ) (q depth : ℕ→ℕ) (base : Offer)
    (P : ℕ→Graph→DegreeGateHostMarkedObject→Prop) (w : PrefixTrace (lowerCommonSteps N))
    (hw : traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w) :
    offThinNativeSelectedTailPath N depth base P w=
      offThinNativeMiddlePath N q depth base P w+
      longInjectiveAcceptedDeepIntegral N w depth q (offThinNativeSelectedDeepMask N depth P)
        (fun _=>offShortReleaseActualGradient N base) := by
  let G (i : ℕ) := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
  let J := longInjectiveMiddleLogCut N 10
  let B (i : ℕ) := ∫ b in (0:ℝ)..1,(1-b)*longInjectiveActualDeepScore N (depth i) (q i) (G i)
    (offThinNativeSelectedAbove N (depth i) J (G i) (P i (G i))) (offShortReleaseActualGradient N base (G i)) b
  have hPoint (i : ℕ) :
      (∫ b in (0:ℝ)..1,(1-b)*longInjectiveActualDeepScore N (depth i) (q i) (G i)
        (offThinNativeSelectedDeepMask N depth P i (G i)) (offShortReleaseActualGradient N base (G i)) b)=
      if ordinaryQuarterJoin N≤ i then B i else 0 := by
    by_cases hi : ordinaryQuarterJoin N≤ i
    · have hMask : offThinNativeSelectedDeepMask N depth P i (G i)=
          offThinNativeSelectedAbove N (depth i) J (G i) (P i (G i)) := by
        funext z
        exact propext ⟨fun h=>h.2,fun h=>⟨hi,h⟩⟩
      simp only [hMask,if_pos hi,B]
    · simp [offThinNativeSelectedDeepMask,hi,longInjectiveActualDeepScore,longInjectivePhysicalSelectedDeep,
        off_thin_list_sum_const_zero]
  have hDeep : longInjectiveAcceptedDeepIntegral N w depth q (offThinNativeSelectedDeepMask N depth P)
      (fun _=>offShortReleaseActualGradient N base)=∑ i∈ordinaryThinBand N,B i := by
    unfold longInjectiveAcceptedDeepIntegral
    simp only [←off_thin_native_middle_prefix_host_eq (lowerCommonSteps N)]
    change (∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,(1-b)*
      longInjectiveActualDeepScore N (depth i) (q i) (G i) (offThinNativeSelectedDeepMask N depth P i (G i))
        (offShortReleaseActualGradient N base (G i)) b)=_
    simp_rw [hPoint]
    rw [←Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _=>rfl)
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,ordinaryThinBand,Finset.mem_Ico,and_comm]
  rw [hDeep]
  unfold offThinNativeSelectedTailPath offThinNativeMiddlePath
  simp only [ordinaryThinBand,ordinaryQuarterJoin]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hAt : offLongRootJointGuard r N i (G i) := by
    simpa only [G,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
      longInjective_accepted_stage_good _ 0 (physicalCompleteGraph N) w hw i (Finset.mem_Ico.mp hi).2.le
  exact off_thin_native_selected_tail_host_split N (depth i) (q i) J (G i) base (P i (G i)) hAt.1.2.2

/-- A single floor pays every literal selected unretained path above
the strict cutoff. The selector may depend on the original index,
host, and mark, and can include another owner's larger cutoff. -/
theorem off_thin_actual_selected_tail_path_abs (r L : ℕ) (base : Offer) (D₀ : ℕ→ℕ→ℕ) :
    ∃ q D : ℕ→ℕ→ℕ,(∀ N i,D₀ N i≤D N i) ∧
      (∀ N i,q N i+longInjectiveMiddleLogCut N 10+1≤D N i) ∧
      ∀ᶠ N : ℕ in atTop,∀ (depth : ℕ→ℕ),(∀ i,D N i≤depth i)→
        ∀ (P : ℕ→Graph→DegreeGateHostMarkedObject→Prop) (w : PrefixTrace (lowerCommonSteps N)),
          traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w→
          |offThinNativeSelectedTailPath N depth base P w|≤97*(N:ℝ)^(-4:ℝ) := by
  let Ready (N : ℕ) (Q : ℕ→ℕ) : Prop :=
    ∀ q : ℕ→ℕ,(∀ i,Q i≤q i) →
      ∀ (d : ℕ→ℕ) (P : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
        (w : PrefixTrace (lowerCommonSteps N)),
        traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w →
        |offThinNativeMiddlePath N q d base P w|≤96*(N:ℝ)^(-4:ℝ)
  have hMidReady : ∀ᶠ N : ℕ in atTop,∃ Q,Ready N Q :=
    off_thin_actual_middle_selected_joint_path_bound r L base
  let q (N i : ℕ) := if h : ∃ Q,Ready N Q then Classical.choose h i else 0
  let deep (N : ℕ) (hN : 12≤N) := longInjective_actual_accepted_deep_tail N hN base (q N) 4
  let Ddeep (N i : ℕ) := if hN : 12≤N then Classical.choose (deep N hN) i else 0
  let D (N i : ℕ) := max (D₀ N i) (max (q N i+longInjectiveMiddleLogCut N 10+1) (Ddeep N i))
  refine ⟨q,D,(fun N i=>le_max_left _ _),
    (fun N i=>(le_max_left _ _).trans (le_max_right _ _)),?_⟩
  filter_upwards [hMidReady,off_thin_nominal_joint_live_gradient r base,
    eventually_ge_atTop (12:ℕ)] with N hMid hLive hN
  intro depth hDepth P w hw
  have hM := (Classical.choose_spec hMid) (q N) (fun i=>by
    simpa only [q,dif_pos hMid] using (le_refl (Classical.choose hMid i))) depth P w hw
  let grad (_ : ℕ) (G : Graph) := offShortReleaseActualGradient N base G
  have hw' : traceGood (fun i G=>G.Sublist (physicalCompleteGraph N) ∧
      (liveProposals (physicalCompleteOffers N) G).Nonempty ∧ ∀ e∈G,|grad i G e|≤(N:ℝ))
      0 (physicalCompleteGraph N) w :=
    traceGood_pointwise_mono hLive (lowerCommonSteps N) 0 (physicalCompleteGraph N) w hw
  have hDeep := (Classical.choose_spec (deep N hN)) w grad hw' depth (fun i=>by
    have H : Ddeep N i≤depth i :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hDepth i))
    simpa only [Ddeep,dif_pos hN] using H) (offThinNativeSelectedDeepMask N depth P)
  rw [off_thin_native_selected_tail_path_split r N (q N) depth base P w hw]
  have H := abs_add_le (offThinNativeMiddlePath N (q N) depth base P w)
    (longInjectiveAcceptedDeepIntegral N w depth (q N) (offThinNativeSelectedDeepMask N depth P) grad)
  exact H.trans ((add_le_add hM hDeep).trans_eq (by ring))

#print axioms off_thin_native_selected_tail_host_split
#print axioms off_thin_native_selected_tail_path_split
#print axioms off_thin_actual_selected_tail_path_abs
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
