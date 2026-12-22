module

public import TrueFourCycleLongInjectiveActualOneOrientationSet
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Disjoint root slices of original one-orientation objects. The
fallback is unused on any physically accepted canonical host. -/
def longInjectiveActualSelectedRootRoster
    (N d B L J : ℕ) (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  if H : ∀ f : CutEdge G,f.val.1≤f.val.2 then
    G.toFinset.attach.biUnion fun e=>longInjectiveActualOrientedLongRootSet N d B L J G base e H
  else ∅

theorem longInjective_actual_oriented_long_has_root
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    {w : DegreeGateHostMarkedObject}
    (hw : w∈longInjectiveActualOrientedLongRootSet N d B L J G base e hS) :
    w.1=e.val := by
  have H := (mem_sdiff.mp hw).1
  obtain ⟨τ,_,hτ⟩ := mem_biUnion.mp H
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hτ
  exact (longInjective_actual_oriented_root_type N d B J J k G base τ e hS he hk).1

theorem longInjective_actual_selected_has_root
    (N d B L J : ℕ) (G : Graph) (base : Offer)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset) :
    ∀ w∈longInjectiveActualSelectedRootRoster N d B L J G base,w.1∈G := by
  classical
  intro w hw
  by_cases H : ∀ f : CutEdge G,f.val.1≤f.val.2
  · unfold longInjectiveActualSelectedRootRoster at hw
    rw [dite_eq_left H] at hw
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hw
    have ht : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
      mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
    rw [longInjective_actual_oriented_long_has_root N d B L J G base e H ht he]
    exact List.mem_toFinset.mp e.property
  · rw [longInjectiveActualSelectedRootRoster,dite_eq_right H] at hw
    simp at hw

theorem longInjective_actual_selected_root_filter
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) :
    (longInjectiveActualSelectedRootRoster N d B L J G base).filter (fun w=>w.1=e.val)=
      longInjectiveActualOrientedLongRootSet N d B L J G base e hS := by
  classical
  have ht (f : CutEdge G) : f.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨hComp f.property,List.mem_toFinset.mp f.property⟩
  unfold longInjectiveActualSelectedRootRoster
  rw [dite_eq_left hS]
  ext w
  constructor
  · intro hw
    obtain ⟨hw,hE⟩ := mem_filter.mp hw
    obtain ⟨f,_,hf⟩ := mem_biUnion.mp hw
    have h := longInjective_actual_oriented_long_has_root N d B L J G base f hS (ht f) hf
    have he : f=e := Subtype.ext (h.symm.trans hE)
    simpa only [he] using hf
  · intro hw
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,mem_attach _ _,hw⟩,
      longInjective_actual_oriented_long_has_root N d B L J G base e hS (ht e) hw⟩

theorem longInjective_actual_selected_root_sum
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) (hL : L≤J) (dial : ℝ) :
    (∑ w∈(longInjectiveActualSelectedRootRoster N d B L J G base).filter (fun w=>w.1=e.val),
        degreeGateNativeMarkedCoefficient N d G 1 dial w)=
      offShortActualOneOrientedRow N d B J J G base e hS dial-
      offShortActualOneOrientedRow N d B L J G base e hS dial := by
  rw [longInjective_actual_selected_root_filter N d B L J G base e hComp hS]
  exact longInjective_actual_oriented_long_root_sum N d B L J G base e hS
    (mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩) hL dial
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
