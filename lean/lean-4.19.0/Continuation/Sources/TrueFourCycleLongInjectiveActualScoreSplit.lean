module

public import TrueFourCycleLongInjectiveActualDeepSelector
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_actual_score_group_roots
    (N d : ℕ) (G : Graph) (A : Finset DegreeGateHostMarkedObject)
    (hA : ∀ w∈A,w.1∈G) (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (grad : Edge→ℝ) (b : ℝ) :
    offNativeRetainedDialScore N d G A grad b =
      2*(∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
          grad e*(∑ w∈A.filter (fun w=>w.1=e),degreeGateNativeMarkedCoefficient N d G 1 b w))/
        ((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
  unfold offNativeRetainedDialScore
  congr 2
  let E := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  rw [←sum_fiberwise_of_maps_to (s:=A) (t:=E) (g:=fun w=>w.1)
    (show ∀ w∈A,w.1∈E by
      intro w hw
      have H := hA w hw
      exact mem_filter.mpr ⟨hComp (List.mem_toFinset.mpr H),H⟩)]
  refine sum_congr rfl (fun e _=>?_ )
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun w hw=>by rw [(mem_filter.mp hw).2])

theorem longInjective_actual_selected_root_three_times
    (N d q B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset) (hJ : J≤2*d) (b : ℝ) :
    let Wide := longInjectiveActualOrientedLongRootSet N d B L (2*d) G base e hS
    let Ret := longInjectiveActualOrientedLongRootSet N d B L J G base e hS
    let Mid := longInjectiveMiddleSelectedAt N d q J G e.val
      (longInjectiveActualComplementSelected N d B L J G base)
    let F := degreeGateNativeMarkedCoefficient N d G 1 b
    (∑ z∈Wide,F z)=(∑ z∈Ret,F z)+(∑ z∈Mid,F z)+
      ∑ z∈Wide.filter (fun z=>J<degreeGateNativePositiveCount N d G z ∧ DegreeGateDeepMark d q z),F z := by
  intro Wide Ret Mid F
  have hRet := longInjective_actual_long_root_window_filter N d B L J (2*d) G base e hS hJ
  have hMid := longInjective_actual_middle_selected_exact N d q B L J G base e hS hComp
  change Ret=Wide.filter (fun z=>degreeGateNativePositiveCount N d G z≤J) at hRet
  change Mid=Wide.filter (DegreeGateMiddleMark N d q J G) at hMid
  rw [hRet,hMid]
  simp only [sum_filter,←sum_add_distrib]
  exact sum_congr rfl (fun z _=>longInjective_native_time_split_scalar N d q J G z (F z))

/-- All three integrands are literally the original wide score on
the same graph and ordered mark list. The q that selects deep may
be any common deterministic depth; denominators and gradient are
not changed when moving between bins. -/
theorem longInjective_actual_native_score_split
    (N d q B L J : ℕ) (G : Graph) (base : Offer)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset) (hJ : J≤2*d)
    (grad : Edge→ℝ) (b : ℝ) :
    let Wide := longInjectiveActualSelectedRootRoster N d B L (2*d) G base
    let Ret := longInjectiveActualSelectedRootRoster N d B L J G base
    let Sel := longInjectiveActualComplementSelected N d B L J G base
    offNativeRetainedDialScore N d G Wide grad b=
      offNativeRetainedDialScore N d G Ret grad b+
      longInjectiveActualMiddleScore N d q J G Sel grad b+
      longInjectiveActualDeepScore N d q G Sel grad b := by
  classical
  intro Wide Ret Sel
  let T := liveProposals (physicalCompleteOffers N) G
  let E := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  let F := degreeGateNativeMarkedCoefficient N d G 1 b
  let row (A : Finset DegreeGateHostMarkedObject) (e : Edge) :=
      ∑ z∈A.filter (fun z=>z.1=e),F z
  let mid (e : Edge) := ∑ z∈longInjectiveMiddleSelectedAt N d q J G e Sel,F z
  let deep (e : Edge) := ∑ τ∈T,longInjectivePhysicalSelectedDeep N d q G e τ Sel b
  have hOne (e : Edge) (he : e∈E) :
      2*row Wide e=2*row Ret e+2*mid e+deep e := by
    let f : CutEdge G := ⟨e,List.mem_toFinset.mpr (mem_filter.mp he).2⟩
    have hW := longInjective_actual_selected_root_filter N d B L (2*d) G base f hComp hS
    have hR := longInjective_actual_selected_root_filter N d B L J G base f hComp hS
    have hD := longInjective_actual_deep_selector_sum N d q B L J G base f hS hComp b
    change deep e=_ at hD
    unfold row
    rw [show e=f.val from rfl,hW,hR, hD]
    have H := longInjective_actual_selected_root_three_times N d q B L J G base f hS hComp hJ b
    unfold mid
    linarith only [H]
  have hSum : (∑ e∈E, grad e*(2*row Wide e))=
      (∑ e∈E,grad e*(2*row Ret e))+(∑ e∈E,grad e*(2*mid e))+(∑ e∈E,grad e*deep e) := by
    simp only [←sum_add_distrib]
    refine sum_congr rfl (fun e he=>?_ )
    rw [hOne e he]
    ring
  have hPull (r : Edge→ℝ) : (∑ e∈E,grad e*(2*r e))=2*(∑ e∈E,grad e*r e) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)
  rw [hPull,hPull,hPull] at hSum
  rw [longInjective_actual_score_group_roots N d G Wide
    (longInjective_actual_selected_has_root N d B L (2*d) G base hComp) hComp grad b,
    longInjective_actual_score_group_roots N d G Ret
    (longInjective_actual_selected_has_root N d B L J G base hComp) hComp grad b]
  change (2*(∑ e∈E,grad e*row Wide e))/(T.card:ℝ)=
    (2*(∑ e∈E,grad e*row Ret e))/(T.card:ℝ)+
    (2*(∑ e∈E,grad e*mid e))/(T.card:ℝ)+(∑ e∈E,grad e*deep e)/(T.card:ℝ)
  rw [hSum,add_div,add_div]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
