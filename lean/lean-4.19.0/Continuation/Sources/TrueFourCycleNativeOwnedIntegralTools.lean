module

public import TrueFourCycleNativeLateOwnFiber
public import TrueFourCycleNativeDeclaredBraceTelescope
public import TrueFourCycleEffectiveMappedPathCovariance
@[expose] public section

/-! Measured adapter for additional predicates on the original
action ledger, with no extra rejection in the clock sampler. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d q : ℕ}

def originalOwnedRawCore
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (own : CatalogTape Root g os B→Prop) (x : RealKeys os Bool→ℝ) : ℝ :=
  let P := actualPresentation Root g os B hinit
  let U := scopedCatalogueAnswerHistory catalog seed ban q (sixGroupedPhysicalStages phys T r t)
  let stop := U.stopAtMarkerGuard (sequenceGuard (fun z=>extraSnapshot P seed seen z=∅)) []
  ownedCompletedSixScore own (stop.run (x∘scopedReplayClockPhysical ban))

set_option maxHeartbeats 9000000 in
theorem original_owned_raw_core_measurable [Fintype Root]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (own : CatalogTape Root g os B→Prop) :
    Measurable (originalOwnedRawCore hinit seed seen ban phys T q r t own) := by
  classical
  let P := actualPresentation Root g os B hinit
  let Js := sixGroupedPhysicalStages phys T r t
  let U := scopedCatalogueAnswerHistory catalog seed ban q Js
  let k (x : RealKeys os Bool→ℝ) : ScopeKeys g os B ban Bool→ℝ := x∘scopedReplayClockPhysical ban
  let guard := sequenceGuard (fun z=>extraSnapshot P seed seen z=∅)
  let stop := U.stopAtMarkerGuard guard []
  have hE := scoped_catalogue_answer_history_observable (Root:=Root) catalog seed ban q Js k
    (fun u=>measurable_pi_apply (scopedReplayClockPhysical ban u))
  have hS := marker_guard_preserves_fibers guard k [] U hE
  intro A _
  have hEvent := hS.event (fun z=>ownedCompletedSixScore own (z.1.map observedMarker,z.2)∈A)
  convert hEvent using 1
  ext x
  change ownedCompletedSixScore own (stop.run (k x))∈A↔
    ownedCompletedSixScore own ((stop.observedRun (k x)).1.map observedMarker,
      (stop.observedRun (k x)).2)∈A
  rw [observed_run_markers_eq_actual stop (k x)]

set_option maxHeartbeats 14000000 in
theorem actual_direct_owned_raw_integral_eq_clean [Fintype Root]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (T : OfferType os) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j)) (own : CatalogTape Root g os B→Prop)
    (hOwn : ∀ (y : ScopeKeys g os B ban Bool→ℝ) (u : EffectiveScopedBase g os B ban),
      let P := actualPresentation Root g os B hinit
      let U := scopedCatalogueAnswerHistory catalog seed ban q (sixGroupedPhysicalStages phys T r t)
      rawMarkerOf ban u=T →
      extraSnapshot P seed seen (U.run y).1=∅ →
      (∃ c a,Action.read c a∈(U.run y).1 ∧ logicalMarkerOf (Root:=Root) seed ban a=u) →
      declaredEffectiveCoreBrace ban phys localOrd q r t u y≠0 →
      own (U.run y).1) :
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (∫ x,originalOwnedRawCore hinit seed seen ban phys T q r t own x ∂ν)=
      ∫ x,declaredPhysicalCoreClean hinit seed seen ban phys T q r t x ∂ν := by
  classical
  intro ν
  let Q := ScopeKeys g os B ban Bool
  let K := RealKeys os Bool
  let W : Measure (Tape Q K ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let Right (x : Tape Q K ℝ) : K→ℝ := fun a=>x (.inr a)
  have hR : MeasurePreserving Right W ν :=
    clock_marginal_embedding clockMeasure ⟨Sum.inr,Sum.inr_injective⟩
  have hOw := actual_clean_axis_owned_integral_eq_clean_integral hinit seed seen ban hCanon hAll hBan
    phys localOrd T q hLen hCap r t hFocus hStart hSup own hOwn
  have hLMeas := original_owned_raw_core_measurable hinit seed seen ban phys T q r t own
  have hRMeas := declared_physical_core_clean_measurable hinit seed seen ban phys T q r t
  rw [←effective_integral_under_measure_preserving hR _ hLMeas,
    ←effective_integral_under_measure_preserving hR _ hRMeas]
  exact hOw

end
end JSP960.TrueFourCycle
