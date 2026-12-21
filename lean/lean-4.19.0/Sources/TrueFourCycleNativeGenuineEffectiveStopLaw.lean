module

public import TrueFourCycleNativeGuardedScopedEffective
@[expose] public section

/-! Exact genuine-to-effective geometry-stop identity, before
paying any marked remainder. The second tape continues with
independent private occurrence coordinates and an immutable named
core. The identity applies to an arbitrary score of the stopped
history and its attempted additional-extra marker. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 2400000 in
theorem actual_geometry_stopped_signed_equals_effective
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
      (Unit⊕Action (Call Root g os B) (Address Root g os B))→ℝ) :
    let Q := ScopeKeys g os B ban Rep
    let K := RealKeys os Rep
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let G := (scopedTimedHistory seed ban D Js).stopAtMarkerGuard (sequenceGuard good) []
    let E := (scopedCatalogueHistory (logicalEffectiveCatalog ban) seed ban D Js).stopAtMarkerGuard
      (sequenceGuard good) []
    (∫ x : Tape Q K ℝ,score (G.run (fun q=>x (.inr (scopedReplayClockPhysical ban q))))
      ∂PriorityClockLaw.clockMeasure clockMeasure) =
      ∫ x : Tape Q K ℝ,score (E.run (fun q=>x (.inl q))) ∂PriorityClockLaw.clockMeasure clockMeasure := by
  classical
  intro Q K P good G E
  refine (actual_scoped_geometry_stop_exact_signed hinit seed seen ban D Js hLen
    hRoot hWord hCap hCanon hAll hBan score).trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x=>congrArg score
    (actual_scoped_geometry_and_effective_stop_are_identical hinit seed seen ban D Js hRoot
      (fun j hj=>(hWord j hj).1) hCanon hAll hBan (fun q=>x (.inl q)))

end
end JSP960.TrueFourCycle

