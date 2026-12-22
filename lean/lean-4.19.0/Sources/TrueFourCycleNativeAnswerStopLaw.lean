module

public import TrueFourCycleNativeAnswerGuardedEquivalence
@[expose] public section

/-! Exact genuine-to-effective stopped signed transfer for all
recorded stage answers, including a six-world brace on completed
histories. The geometry stop and the actual raw-type selector are
the same on both sides. A change to a different logical hybrid
selector is not asserted to follow from this equality. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _
local instance : DecidableEq (RealKeys os Rep) := Classical.decEq _

theorem scoped_complete_answer_vector_is_literal
    (cat : Call Root g os B→List (Address Root g os B))
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (x : ScopeKeys g os B ban Rep→ℝ) :
    ((scopedCatalogueAnswerHistory cat seed ban D Js).run x).2=
      Js.map (fun J=>(timed (x∘scopedStageClock seed ban J) cat nextCall D J.root J.horizon).2) := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [scopedCatalogueAnswerHistory,List.map_cons,run_bind,mapOutcome_run,relabel_runs,
      annotatedTimed_runs,ih]

set_option maxHeartbeats 3900000 in
theorem actual_stopped_signed_answers_equal_effective
    [Fintype Root] [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (score : List (Action (Call Root g os B) (Address Root g os B))×
      (List Bool⊕Action (Call Root g os B) (Address Root g os B))→ℝ) :
    let Q := ScopeKeys g os B ban Rep
    let K := RealKeys os Rep
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let G := (scopedCatalogueAnswerHistory catalog seed ban D Js).stopAtMarkerGuard (sequenceGuard good) []
    let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban D Js).stopAtMarkerGuard
      (sequenceGuard good) []
    (∫ x : Tape Q K ℝ,score (G.run (fun q=>x (.inr (scopedReplayClockPhysical ban q))))
      ∂PriorityClockLaw.clockMeasure clockMeasure) =
      ∫ x : Tape Q K ℝ,score (E.run (fun q=>x (.inl q))) ∂PriorityClockLaw.clockMeasure clockMeasure := by
  classical
  intro Q K P good G E
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let A := Action (Call Root g os B) (Address Root g os B)
  let U := scopedCatalogueAnswerHistory catalog seed ban D Js
  let U₀ := scopedTimedHistory seed ban D Js
  let guard := sequenceGuard good
  let G₀ := U₀.stopAtMarkerGuard guard []
  let kind : Q→K := scopedReplayClockPhysical ban
  let noMarkers : SeenMarkers Q K A := fun _ => none
  let S := G.stopWithMarkers kind noMarkers
  let S₀ := G₀.stopWithMarkers kind noMarkers
  have hEraseU : U.mapOutcome (fun _=>())=U₀ :=
    (scoped_catalogue_answer_history_erase catalog seed ban D Js).trans (scopedCatalogueHistory_native seed ban D Js)
  have hEraseG : G.mapOutcome (Sum.map (fun _=>()) id)=G₀ := by
    rw [←mapOutcome_markerGuard]
    exact congrArg (fun X=>X.stopAtMarkerGuard guard []) hEraseU
  have hEraseS : S.mapOutcome (Sum.map (Sum.map (fun _=>()) id) id)=S₀ :=
    (mapOutcome_stopWithMarkers (Sum.map (fun _ : List Bool => ()) id) G kind noMarkers).symm.trans
      (congrArg (fun X => X.stopWithMarkers kind noMarkers) hEraseG)
  have hEqual (x : Q→ℝ) : S.run x=((G.run x).1,.inl (G.run x).2) := by
    cases h : (S.run x).2 with
    | inl a =>
      have hG := G.marker_completion_is_exact kind x (fun _=>none) a h
      exact Prod.ext (congrArg Prod.fst hG).symm (h.trans (congrArg Sum.inl (congrArg Prod.snd hG).symm))
    | inr z =>
      obtain ⟨⟨p,a⟩,⟨q,b⟩⟩ := z
      have hS : (S₀.run x).2=.inr ((p,a),(q,b)) := by
        rw [←hEraseS,mapOutcome_run,h]
        rfl
      exact (actual_scoped_owner_cannot_stop_before_geometry hinit seed seen ban D Js hLen
        hRoot hWord hCap hCanon hAll hBan x p q a b hS).elim
  let enlarged (z : List A×((List Bool⊕A)⊕((Q×A)×(Q×A)))) : ℝ :=
    match z.2 with
    | .inl a=>score (z.1,a)
    | .inr _=>0
  have hL : MeasurableFibers (fun x : Tape Q K ℝ=>U.observedRun (fun q=>x (.inl q))) :=
    scoped_catalogue_answer_history_observable catalog seed ban D Js _ (fun _=>measurable_pi_apply _)
  have hR : MeasurableFibers (fun x : Tape Q K ℝ=>U.observedRun (fun q=>x (.inr (kind q)))) :=
    scoped_catalogue_answer_history_observable catalog seed ban D Js _ (fun _=>measurable_pi_apply _)
  have hs := exact_stopped_signed_of_full_observed_fibers clockMeasure kind G enlarged
    (marker_guard_preserves_fibers guard _ [] U hR) (marker_guard_preserves_fibers guard _ [] U hL)
  change (∫ x : Tape Q K ℝ,enlarged (S.run (fun q=>x (.inr (kind q))))
      ∂PriorityClockLaw.clockMeasure clockMeasure) =
    (∫ x : Tape Q K ℝ,enlarged (S.run (fun q=>x (.inl q)))
      ∂PriorityClockLaw.clockMeasure clockMeasure) at hs
  simp only [hEqual,enlarged] at hs
  refine hs.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x=>congrArg score
    (actual_scoped_answer_geometry_and_effective_stop_are_identical hinit seed seen ban D Js hRoot
      (fun j hj=>(hWord j hj).1) hCanon hAll hBan (fun q=>x (.inl q)))

end
end JSP960.TrueFourCycle

