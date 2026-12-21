module

public import TrueFourCycleNativeReservedNamedScope
public import TrueFourCycleNativeActualPinCoupling
@[expose] public section

/-! The genuine geometry stop has measurable output fibers and
retains exactly one logical owner of every real clock read so far.
No form of the favorable shape event is used to get this fact. -/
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

set_option maxHeartbeats 3500000 in
theorem actual_geometry_stop_fibers_and_clean_raw_owner
    [Fintype Root] [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed) :
    let Q := ScopeKeys g os B ban Rep
    let K := RealKeys os Rep
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let G := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard (sequenceGuard good) []).readProgram
    MeasurableFibers (G.run : (Q→ℝ)→_) ∧
    MeasurableFibers (fun x : Tape Q K ℝ=>(G.run (fun q=>x (.inr (scopedReplayClockPhysical ban q)))).1) ∧
    (∀ x : Tape Q K ℝ,NoConflict (scopedReplayClockPhysical ban)
      (G.run (fun q=>x (.inr (scopedReplayClockPhysical ban q)))).1) := by
  classical
  intro Q K P good G
  let U := scopedTimedHistory seed ban D Js
  let G₀ := U.stopAtMarkerGuard (sequenceGuard good) []
  let kind : Q→K := scopedReplayClockPhysical ban
  let S := G₀.stopWithMarkers kind (fun _=>none)
  have hU : MeasurableFibers (fun x : Tape Q K ℝ=>U.observedRun (fun q=>x (.inr (kind q)))) :=
    scopedTimedHistory_observable seed ban D Js _ (fun _=>measurable_pi_apply _)
  have hObs := marker_guard_preserves_fibers (sequenceGuard good) _ [] U hU
  have hTrace : MeasurableFibers (fun x : Tape Q K ℝ=>(G.run (fun q=>x (.inr (kind q)))).1) := by
    have hRun := hObs.comp (fun z=>observedQueries z.1)
    simpa only [Function.comp_def,←projected_observed_queries,projected_readProgram_reads,G,G₀] using hRun
  have hFree (x : Tape Q K ℝ) : NoConflict kind (G.run (fun q=>x (.inr (kind q)))).1 := by
    let get : Q→ℝ := fun q=>x (.inr (kind q))
    cases h : (S.run get).2 with
    | inl a =>
      have hSame := G₀.completed_marker_has_all_queries kind get (fun _=>none) a h
      have hN := marked_stopped_reads_noConflict kind get (fun _=>none) G₀
      change NoConflict kind (G₀.readProgram.run get).1
      rw [projected_readProgram_reads,←hSame]
      exact hN
    | inr z =>
      obtain ⟨⟨q,d⟩,⟨r,e⟩⟩ := z
      exact (actual_scoped_owner_cannot_stop_before_geometry hinit seed seen ban D Js hLen
        hRoot hWord hCap hCanon hAll hBan get q r d e h).elim
  exact ⟨G₀.readProgram_measurable_from_observed (fun x=>x)
    (marker_guard_preserves_fibers (sequenceGuard good) _ [] U
      (scopedTimedHistory_observable seed ban D Js (fun x=>x) (fun _=>measurable_pi_apply _))),
    hTrace,hFree⟩

end
end JSP960.TrueFourCycle

