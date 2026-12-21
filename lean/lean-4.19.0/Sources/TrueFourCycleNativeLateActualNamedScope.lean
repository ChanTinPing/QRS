module

public import TrueFourCycleNativeLateTrueStoppedScope
public import TrueFourCycleNativeMixedConeDistinctPositive
public import TrueFourCycleNativeReservedNamedScope
@[expose] public section

/-! Unread named clocks in the very same stopped answer tape.
The exclusion is of the physical type and thus covers *all*
replicas. An eager standalone read would violate it just as
an invocation would. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem physical_type_of_any_scoped_catalogue_read
    (seed : Finset Edge) (ban : Finset Offer) (q : ScopeKeys g os B ban Rep)
    (c : Call Root g os B) (o : Address Root g os B)
    (h : isScopedCatalogRead seed ban q (Action.read c o)) :
    (scopedReplayClockPhysical ban q).1=o.2 := by
  obtain ⟨c',u,_,he,hQ⟩ := h
  cases he
  rw [hQ]
  exact (rawMarkerOf_logicalMarkerOf seed ban o)

theorem true_answer_sweep_unread_named_type_if_not_a_physical_read
    (seed : Finset Edge) (ban : Finset Offer) (q : ℕ)
    (Js : List (ScopedStage Root g os B Rep))
    (guard : List (ScopedAct Root g os B)→ScopedAct Root g os B→Bool)
    (x : ScopeKeys g os B ban Rep→ℝ) (a : OfferType os) :
    let G := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    (∀ c o,Action.read c o∈(G.run x).1 → (o : Address Root g os B).2.val≠a.val) →
    ∀ rep : Rep,((Sum.inl a,rep) : ScopeKeys g os B ban Rep)∉(G.queryProgram.run x).1 := by
  classical
  intro G hNever rep hQ
  let U := (scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []
  have hMap : G.mapOutcome (Sum.map (fun _ : List Bool=>()) id)=U := by
    unfold G U
    rw [←AnnotatedProgram.mapOutcome_markerGuard,
      scoped_catalogue_answer_history_erase,scopedCatalogueHistory_native]
  have hRun : (U.run x).1=(G.run x).1 := by rw [←hMap,AnnotatedProgram.mapOutcome_run]
  have hSlots : (U.readProgram.run x).1=(G.queryProgram.run x).1 := by
    rw [←hMap,AnnotatedProgram.read_and_query_program_same_slots,AnnotatedProgram.mapOutcome_query_reads]
  have hA : AllAsks (isScopedCatalogRead seed ban) U :=
    (scopedTimedHistory_allAsks seed ban q Js).markerGuard guard []
  obtain ⟨act,hAct,hType⟩ := hA.has_event_of_read x (hSlots.symm ▸ hQ)
  obtain ⟨c,o,hC,hEq,hKey⟩ := hType
  have hExact : (scopedReplayClockPhysical ban (Sum.inl a,rep)).1=o.2 :=
    physical_type_of_any_scoped_catalogue_read seed ban _ c o ⟨c,o,hC,rfl,hKey⟩
  exact hNever c o (hRun ▸ (hEq ▸ hAct)) (congrArg Subtype.val hExact.symm)

theorem actual_answer_sweep_combines_named_and_private_unread [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (q : ℕ)
    (Js : List (ScopedStage Root g os B Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCap : ∀ J∈Js,q+J.root.history.back.length≤B)
    (hAll : within seen g.toFinset=seed)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (hNE : ∀ e w,(e,w)∈late→w≠[])
    (named : Finset (OfferType os×Rep)) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let G := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    (∀ e w,(e,w)∈late→¬OldPrivateReadWord seed ban e (G.run x).1 w) →
    (∀ T∈named,∀ c o,Action.read c o∈(G.run x).1 → (o : Address Root g os B).2.val≠T.1.val) →
    ∀ a∈(G.queryProgram.run x).1,a∈outsideSelectedNamedAndPrivateCones ban late named := by
  classical
  intro P guard G hPriv hNamed a ha
  refine Finset.mem_sdiff.mpr ⟨true_answer_sweep_private_cones_unread hinit seed seen ban q Js
    hRoot hWord hCap hAll x late hNE hPriv a ha,?_⟩
  intro hA
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hA
  exact true_answer_sweep_unread_named_type_if_not_a_physical_read seed ban q Js guard x T.1
    (hNamed T hT) T.2 ha

end
end JSP960.TrueFourCycle
