module

public import TrueFourCycleNativeLateIntegratedExterior
@[expose] public section

/-! The finite grouped-clock errors now sum over the entire real
physical marker roster, retaining one original iid tape and the
actual clean physical score on the declared core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

def declaredPhysicalCoreClean
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) : ℝ :=
  let P := actualPresentation Root g os B hinit
  let Js := sixGroupedPhysicalStages phys T r t
  let U := scopedCatalogueAnswerHistory catalog seed ban q Js
  let G := U.stopAtMarkerGuard (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []
  completedSixScore (G.run (x∘scopedReplayClockPhysical ban))

set_option maxHeartbeats 12000000 in
theorem declared_physical_core_clean_measurable
    [Fintype Root] (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) :
    Measurable (declaredPhysicalCoreClean hinit seed seen ban phys T q r t) := by
  classical
  let P := actualPresentation Root g os B hinit
  let Js := sixGroupedPhysicalStages phys T r t
  let U := scopedCatalogueAnswerHistory catalog seed ban q Js
  let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
  let G := U.stopAtMarkerGuard guard []
  let k (x : RealKeys os Bool→ℝ) : ScopeKeys g os B ban Bool→ℝ := x∘scopedReplayClockPhysical ban
  have hE := scoped_catalogue_answer_history_observable (Root:=Root) catalog seed ban q Js k
    (fun u=>measurable_pi_apply (scopedReplayClockPhysical ban u))
  have hS := marker_guard_preserves_fibers guard k [] U hE
  intro A _
  have h := hS.event (fun z=> (match z.2 with
    | .inl bits => signedSixReadout bits
    | .inr _ => 0)∈A)
  convert h using 1
  ext x
  change completedSixScore (G.run (k x))∈A↔(match (G.observedRun (k x)).2 with
    | .inl bits => signedSixReadout bits
    | .inr _ => 0)∈A
  unfold completedSixScore
  rw [congrArg Prod.snd (observed_run_markers_eq_actual G (k x))]
  cases (G.run (k x)).2 <;> rfl

def declaredEffectiveCoreBrace
    (ban : Finset Offer) (phys : OfferType os≃Fin m)
    (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (u : EffectiveScopedBase g os B ban) (y : ScopeKeys g os B ban Bool→ℝ) : ℝ :=
  let num := groupedClockOrdinal (rawMarkerOf ban) phys localOrd
  let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
  activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num y)

set_option maxHeartbeats 23000000 in
theorem declared_core_signed_sum_error_le_exact_exterior_mass
    [Fintype Root] (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j)) :
    let μ : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    |(∑ T : OfferType os,∫ x,declaredPhysicalCoreClean hinit seed seen ban phys T q r t x ∂ν) -
      ∑ u : EffectiveScopedBase g os B ban,∫ y,declaredEffectiveCoreBrace ban phys localOrd q r t u y ∂μ|≤
      ∑ u : EffectiveScopedBase g os B ban,
        (μ (effectiveCoreExteriorEvent hinit seed seen ban phys localOrd q r t u)).toReal := by
  classical
  intro μ ν
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
  let Q := ScopeKeys g os B ban Bool
  let K := RealKeys os Bool
  let ρ : Measure (Tape Q K ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let Right (x : Tape Q K ℝ) : K→ℝ := fun a=>x (.inr a)
  have hR : MeasurePreserving Right ρ ν :=
    clock_marginal_embedding clockMeasure ⟨Sum.inr,Sum.inr_injective⟩
  let A (T : OfferType os) := ∫ x,declaredPhysicalCoreClean hinit seed seen ban phys T q r t x ∂ν
  let F (u : EffectiveScopedBase g os B ban) := ∫ y,declaredEffectiveCoreBrace ban phys localOrd q r t u y ∂μ
  let M (u : EffectiveScopedBase g os B ban) :=
    (μ (effectiveCoreExteriorEvent hinit seed seen ban phys localOrd q r t u)).toReal
  have each (T : OfferType os) : |A T-∑ u∈Finset.univ.filter (fun u=>raw u=T),F u|≤
      ∑ u∈Finset.univ.filter (fun u=>raw u=T),M u := by
    have hMeas := declared_physical_core_clean_measurable hinit seed seen ban phys T q r t
    have hP := integral_map hR.aemeasurable
      (hMeas.aestronglyMeasurable : AEStronglyMeasurable _ (Measure.map Right ρ))
    rw [hR.map_eq] at hP
    unfold A
    rw [hP]
    exact declared_core_clean_raw_fiber_integral_error_le_effective_exterior hinit seed seen ban hCanon
      hAll hBan phys localOrd T q hLen hCap r t hFocus hStart hSup
  change |∑ T,A T - ∑ u,F u| ≤ ∑ u,M u
  rw [←Finset.sum_fiberwise Finset.univ raw F,←Finset.sum_sub_distrib]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun T _=>each T))).trans_eq
    (Finset.sum_fiberwise Finset.univ raw M)

end
end JSP960.TrueFourCycle
