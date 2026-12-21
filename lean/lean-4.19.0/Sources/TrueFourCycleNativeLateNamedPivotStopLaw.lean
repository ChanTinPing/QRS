module

public import TrueFourCycleNativeLateScopedStoppedBits
public import TrueFourCycleNativeLateNamedPivotCap
public import TrueFourCycleNativeLateCheckedScopeAdmission
@[expose] public section

/-! On a fixed preplanted core, unmarked late geometry rejection
has exactly the same probability under the effective and the
physical tapes. This is useful for the bounded named-pivot roster
of a tetrahedron; it is not a way to sum all exterior pivots. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.FirstRead AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
variable [Fintype Root] [Fintype Rep]

set_option maxHeartbeats 7000000 in
theorem preplanted_late_rejection_physical_effective_probability_eq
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
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let G := (scopedCatalogueAnswerHistory catalog seed ban D Js).stopAtMarkerGuard guard []
    let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban D Js).stopAtMarkerGuard guard []
    let A : Set (K→ℝ) := {x | ∃ z,(G.run (x∘scopedReplayClockPhysical ban)).2=.inr z}
    let C : Set (Q→ℝ) := {x | ∃ z,(E.run x).2=.inr z}
    (PriorityClockLaw.clockMeasure clockMeasure) C=(PriorityClockLaw.clockMeasure clockMeasure) A := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro Q K P guard G E A C
  let μ : Measure (Tape Q K ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  obtain ⟨F,hF,hPin⟩ := actual_geometry_tape_coupling_answers_effective_and_old_pins hinit seed seen
    ban D Js hLen hRoot hWord hCap hCanon hAll hBan
  let inL : Q↪Q⊕K := ⟨Sum.inl,Sum.inl_injective⟩
  let inR : K↪Q⊕K := ⟨Sum.inr,Sum.inr_injective⟩
  let left (x : Tape Q K ℝ) : Q→ℝ := x∘inL
  let right (x : Tape Q K ℝ) : K→ℝ := x∘inR
  have hA : MeasurableSet A := by
    have hG := scoped_catalogue_answer_history_observable catalog seed ban D Js
      (fun x : K→ℝ=>x∘scopedReplayClockPhysical ban) (fun _=>measurable_pi_apply _)
    have hS := (marker_guard_preserves_fibers guard
      (fun x : K→ℝ=>x∘scopedReplayClockPhysical ban) [] _ hG).event (fun w=>∃ z,w.2=.inr z)
    convert hS using 1
    ext x
    change (∃ z,(G.run (x∘scopedReplayClockPhysical ban)).2=.inr z)↔
      ∃ z,(G.observedRun (x∘scopedReplayClockPhysical ban)).2=.inr z
    rw [congrArg Prod.snd (observed_run_markers_eq_actual G (x∘scopedReplayClockPhysical ban))]
  have hC : MeasurableSet C := by
    have hE := scoped_catalogue_answer_history_observable (logicalEffectiveCatalog ban) seed ban D Js
      (fun x : Q→ℝ=>x) (fun _=>measurable_pi_apply _)
    have hS := (marker_guard_preserves_fibers guard id [] _ hE).event (fun w=>∃ z,w.2=.inr z)
    convert hS using 1
    ext x
    change (∃ z,(E.run x).2=.inr z)↔∃ z,(E.observedRun x).2=.inr z
    rw [congrArg Prod.snd (observed_run_markers_eq_actual E x)]
  have hL : MeasurePreserving left μ (PriorityClockLaw.clockMeasure clockMeasure) :=
    clock_marginal_embedding clockMeasure inL
  have hR : MeasurePreserving right μ (PriorityClockLaw.clockMeasure clockMeasure) :=
    clock_marginal_embedding clockMeasure inR
  have hEq : right ⁻¹' A=F ⁻¹'(left ⁻¹' C) := by
    ext x
    change (∃ z,(G.run ((right x)∘scopedReplayClockPhysical ban)).2=.inr z)↔
      ∃ z,(E.run (left (F x))).2=.inr z
    have hLink := (hPin x).2.1
    change G.run ((right x)∘scopedReplayClockPhysical ban)=E.run (left (F x)) at hLink
    rw [hLink]
  rw [←hL.measure_preimage hC.nullMeasurableSet,←hR.measure_preimage hA.nullMeasurableSet,
    hEq,hF.measure_preimage (hL.measurable hC).nullMeasurableSet]

end
end JSP960.TrueFourCycle

