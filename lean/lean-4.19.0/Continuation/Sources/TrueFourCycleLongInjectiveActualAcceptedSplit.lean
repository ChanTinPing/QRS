module

public import TrueFourCycleLongInjectiveActualScoreSplit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators Interval
noncomputable section

theorem longInjective_actual_stage_host_eq
    (H i : ℕ) (G : Graph) (w : PrefixTrace H) :
    offTraceHostAt H i G w=longInjectiveAcceptedHostAt G w i := by
  induction H generalizing i G with
  | zero => cases i <;> rfl
  | succ H ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (advance G w.1) w.2

def longInjectiveNativeWideAcceptedDebt
    (N B L : ℕ) (base : Offer) (depth : ℕ→ℕ) (grad : ℕ→Graph→Edge→ℝ)
    (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    let A := longInjectiveActualSelectedRootRoster N (depth i) B L (2*(depth i)) G base
    (1-b)*offNativeRetainedDialScore N (depth i) G A (grad i G) b

/-- Source-level exact accepted-trace decomposition from one wide
original bank. The same fixed cutoff (10 in the logarithmic
parameter) is used for both the retained and middle terms. -/
theorem longInjective_native_wide_accepted_split
    (N B L : ℕ) (base : Offer) (depth q : ℕ→ℕ) (grad : ℕ→Graph→Edge→ℝ)
    (w : PrefixTrace (lowerCommonSteps N))
    (hDepth : ∀ i,longInjectiveMiddleLogCut N 10≤2*depth i)
    (hHost : ∀ i<lowerCommonSteps N,
      let G := longInjectiveAcceptedHostAt (physicalCompleteGraph N) w i
      G.toFinset⊆(physicalCompleteGraph N).toFinset ∧ ∀ f : CutEdge G,f.val.1≤f.val.2) :
    let Sel (i : ℕ) (G : Graph) :=
      longInjectiveActualComplementSelected N (depth i) B L (longInjectiveMiddleLogCut N 10) G base
    longInjectiveNativeWideAcceptedDebt N B L base depth grad w =
      longInjectiveNativeRetainedAcceptedDebt N B L base depth grad w+
      longInjectiveAcceptedMiddleIntegral N w depth q 10 Sel grad+
      longInjectiveAcceptedDeepIntegral N w depth q Sel grad := by
  intro Sel
  unfold longInjectiveNativeWideAcceptedDebt longInjectiveNativeRetainedAcceptedDebt
    longInjectiveAcceptedMiddleIntegral longInjectiveAcceptedDeepIntegral
  simp only [longInjective_actual_stage_host_eq,←sum_add_distrib]
  refine sum_congr rfl (fun i hi=>?_ )
  let G := longInjectiveAcceptedHostAt (physicalCompleteGraph N) w i
  let W := longInjectiveActualSelectedRootRoster N (depth i) B L (2*(depth i)) G base
  let R := longInjectiveActualSelectedRootRoster N (depth i) B L (longInjectiveMiddleLogCut N 10) G base
  let F (b : ℝ) := (1-b)*offNativeRetainedDialScore N (depth i) G R (grad i G) b
  let M (b : ℝ) := (1-b)*longInjectiveActualMiddleScore N (depth i) (q i)
    (longInjectiveMiddleLogCut N 10) G (Sel i G) (grad i G) b
  let D (b : ℝ) := (1-b)*longInjectiveActualDeepScore N (depth i) (q i) G (Sel i G) (grad i G) b
  have hF : IntervalIntegrable F volume 0 1 := by
    have H : Continuous (offNativeRetainedDialScore N (depth i) G R (grad i G)) := by
      unfold offNativeRetainedDialScore
      simp only [mul_div_assoc]
      exact continuous_const.mul (off_native_retained_signed_dial_continuous N (depth i) G R (grad i G) 1)
    exact ((continuous_const.sub continuous_id).mul H).intervalIntegrable _ _
  have hM : IntervalIntegrable M volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (longInjective_actual_middle_score_continuous N (depth i) (q i)
        (longInjectiveMiddleLogCut N 10) G (Sel i G) (grad i G))).intervalIntegrable _ _
  have hD : IntervalIntegrable D volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (longInjective_actual_deep_continuous N (depth i) (q i) G (Sel i G) (grad i G))).intervalIntegrable _ _
  change (∫ b in (0:ℝ)..1,(1-b)*offNativeRetainedDialScore N (depth i) G W (grad i G) b)=
    (∫ b in (0:ℝ)..1,F b)+(∫ b in (0:ℝ)..1,M b)+(∫ b in (0:ℝ)..1,D b)
  rw [←intervalIntegral.integral_add hF hM,←intervalIntegral.integral_add (hF.add hM) hD]
  refine intervalIntegral.integral_congr (fun b _=>?_ )
  obtain ⟨hComp,hS⟩ := hHost i (mem_range.mp hi)
  have H := longInjective_actual_native_score_split N (depth i) (q i) B L
    (longInjectiveMiddleLogCut N 10) G base hS hComp (hDepth i) (grad i G) b
  unfold F M D W
  rw [H]
  ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
