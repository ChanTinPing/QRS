module

public import TrueFourCycleNativeLateFiberIntegral
public import TrueFourCycleNativeSeedSignedDiscard
public import TrueFourCycleNativeInitialSignedGuard
public import TrueFourCycleNativeLateObservedPositions
@[expose] public section

/-! The exact finite reduction of a raw marked contribution to the
two *marked* stopped losses. In particular the right-hand loss sums
only nonzero logical contributions, and shares the original physical
selector and stopping event for their common raw type. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

def hasCompleted {A E : Type*} : A⊕E→Prop
  | .inl _ => True
  | .inr _ => False

theorem completed_six_score_is_kept_full_answer
    {Q V A : Type*} (P : AnnotatedProgram Q V A (List Bool))
    (guard : List A→A→Bool) (get : Q→V) :
    let G := P.stopAtMarkerGuard guard []
    completedSixScore (G.run get)=
      {x : Q→V | hasCompleted (G.run x).2}.indicator
        (fun x=>signedSixReadout (P.run x).2) get := by
  classical
  intro G
  cases h : (G.run get).2 with
  | inr a =>
    have hn : get∉{x : Q→V | hasCompleted (G.run x).2} := by
      simp [h,hasCompleted]
    simp only [completedSixScore,h,Set.indicator_of_not_mem hn]
  | inl b =>
    have hd : get∈{x : Q→V | hasCompleted (G.run x).2} := by
      simp [h,hasCompleted]
    have he : (P.run get).2=b := congrArg Prod.snd (marker_guard_completed_exact guard get [] P b h)
    simp only [completedSixScore,h,Set.indicator_of_mem hd,he]

theorem sixSignedScore_abs_le_one (z : Fin 6→Bool) : |sixSignedScore z|≤1 := by
  have hRewrite : sixSignedScore z =
    (pathBoolWeight (z 0)-pathBoolWeight (z 1))*
      (pathBoolWeight (z 2)*pathBoolWeight (z 4)-pathBoolWeight (z 3)*pathBoolWeight (z 5)) := by
    unfold sixSignedScore
    ring
  rw [hRewrite,abs_mul]
  have h₁ : |pathBoolWeight (z 0)-pathBoolWeight (z 1)|≤1 := by
    cases h0 : z 0 <;> cases h1 : z 1 <;> simp [pathBoolWeight,h0,h1]
  have h₂ : |pathBoolWeight (z 2)*pathBoolWeight (z 4)-pathBoolWeight (z 3)*pathBoolWeight (z 5)|≤1 := by
    cases h2 : z 2 <;> cases h3 : z 3 <;> cases h4 : z 4 <;> cases h5 : z 5 <;>
      simp [pathBoolWeight,h2,h3,h4,h5]
  simpa only [one_mul] using mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one

set_option maxHeartbeats 10500000 in
theorem actual_full_raw_fiber_transfer_error_is_two_marked_failed_masses
    [Fintype Root] (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (T : OfferType os) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j)) :
    let Q := ScopeKeys g os B ban Bool
    let K := RealKeys os Bool
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys T r t
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    let G := U.stopAtMarkerGuard guard []
    let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban q Js).stopAtMarkerGuard
      guard []
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let μ : Measure (Tape Q K ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let phy (x : Tape Q K ℝ) := fun a=>x (.inr (scopedReplayClockPhysical ban a))
    let log (x : Tape Q K ℝ) := fun a=>x (.inl a)
    let φ (x : Tape Q K ℝ) := signedSixReadout (U.run (phy x)).2
    let ψ (u : EffectiveScopedBase g os B ban) (x : Tape Q K ℝ) :=
      activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num (log x))
    let trueBad := {x | ¬hasCompleted (G.run (phy x)).2 ∧ φ x≠0}
    let effBad u := {x | ¬hasCompleted (E.run (log x)).2 ∧ ψ u x≠0}
    |(∫ x,φ x ∂μ)-∑ u∈Finset.univ.filter (fun u=>raw u=T),(∫ x,ψ u x ∂μ)| ≤
      (μ trueBad).toReal+∑ u∈Finset.univ.filter (fun u=>raw u=T),(μ (effBad u)).toReal := by
  classical
  intro Q K raw num Js P guard U G E f μ phy log φ ψ trueBad effBad
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let J := Finset.univ.filter (fun u=>raw u=T)
  let trueDone := {x : Tape Q K ℝ | hasCompleted (G.run (phy x)).2}
  let effDone := {x : Tape Q K ℝ | hasCompleted (E.run (log x)).2}
  have hO : MeasurableFibers (fun x : Tape Q K ℝ=>U.observedRun (phy x)) :=
    scoped_catalogue_answer_history_observable catalog seed ban q Js phy (fun _=>measurable_pi_apply _)
  have hTrue : MeasurableSet trueDone := by
    have hh := (marker_guard_preserves_fibers guard phy [] U hO).event (fun z=>hasCompleted z.2)
    convert hh using 1
    ext x
    change hasCompleted (G.run (phy x)).2 ↔ hasCompleted (G.observedRun (phy x)).2
    rw [show (G.observedRun (phy x)).2=(G.run (phy x)).2 from
      congrArg Prod.snd (observed_run_markers_eq_actual G (phy x))]
  have hEff : MeasurableSet effDone := by
    let W := scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban q Js
    have hE := scoped_catalogue_answer_history_observable (logicalEffectiveCatalog ban) seed ban q Js log
      (fun _=>measurable_pi_apply _)
    have hh := (marker_guard_preserves_fibers guard log [] W hE).event (fun z=>hasCompleted z.2)
    convert hh using 1
    ext x
    change hasCompleted (E.run (log x)).2 ↔ hasCompleted (E.observedRun (log x)).2
    rw [show (E.observedRun (log x)).2=(E.run (log x)).2 from
      congrArg Prod.snd (observed_run_markers_eq_actual E (log x))]
  have hφ : Measurable φ := by
    intro s _
    have hh := hO.event (fun a=>signedSixReadout a.2∈s)
    convert hh using 1
    ext x
    change signedSixReadout (U.run (phy x)).2∈s ↔ signedSixReadout (U.observedRun (phy x)).2∈s
    rw [show (U.observedRun (phy x)).2=(U.run (phy x)).2 from
      congrArg Prod.snd (observed_run_markers_eq_actual U (phy x))]
  have hψ u : Measurable (ψ u) := by
    have h ψj : Measurable (f ψj) := measurable_routedBraceScore ban num q (r ψj) (t ψj)
    exact (measurable_activePassiveBrace (num u) _ _ _ (h 0) (h 1) (h 2)).comp
      (measurable_pi_lambda _ (fun _=>measurable_pi_apply _))
  have hφ₁ (x : Tape Q K ℝ) : |φ x|≤1 := sixSignedScore_abs_le_one _
  have hF (i : Fin 3) (v : Fin d→ℝ) : f i v=0 ∨ f i v=1 := by
    unfold f routedBraceScore
    cases routedBraceBit ban num q (r i) (t i) v <;> simp [pathBoolWeight]
  have hψ₁ (u : EffectiveScopedBase g os B ban) (x : Tape Q K ℝ) : |ψ u x|≤1 :=
    active_passive_brace_abs_one (num u) (f 0) (f 1) (f 2) _
      (hF 0) (hF 1) (hF 2)
  have hA := integral_signed_discard_by_outer_mass μ φ hφ hφ₁ trueDone trueBad hTrue
    (Filter.Eventually.of_forall (fun x hn hz=>⟨hn,hz⟩))
  have hB (u : EffectiveScopedBase g os B ban) :=
    integral_signed_discard_by_outer_mass μ (ψ u) (hψ u) (hψ₁ u) effDone (effBad u) hEff
      (Filter.Eventually.of_forall (fun x hn hz=>⟨hn,hz⟩))
  have hi (u : EffectiveScopedBase g os B ban) : Integrable (effDone.indicator (ψ u)) μ :=
    (integrate_bounded_real μ (hψ u) 1 (hψ₁ u)).indicator hEff
  have he := actual_clean_raw_brace_integral_eq_grouped_fiber_with_same_stop hinit seed seen ban
    hCanon hAll hBan phys localOrd T q hLen hCap r t hFocus hStart hSup
  have hClean :
      (∫ x,trueDone.indicator φ x ∂μ)=∑ u∈J,(∫ x,effDone.indicator (ψ u) x ∂μ) := by
    rw [←integral_finset_sum J (fun u _=>hi u)]
    have hg : (fun x=>completedSixScore (G.run (phy x)))=trueDone.indicator φ := by
      funext x
      exact completed_six_score_is_kept_full_answer U guard (phy x)
    have hj (x : Tape Q K ℝ) :
        completedIndicator (E.run (log x)).2*(∑ u∈J,ψ u x)=∑ u∈J,effDone.indicator (ψ u) x := by
      cases hx : (E.run (log x)).2 with
      | inl b =>
        have hm : x∈effDone := by simp [effDone,hx,hasCompleted]
        simp only [completedIndicator,hx,one_mul,Set.indicator_of_mem hm]
      | inr a =>
        have hm : x∉effDone := by simp [effDone,hx,hasCompleted]
        simp only [completedIndicator,hx,zero_mul,Set.indicator_of_not_mem hm,Finset.sum_const_zero]
    change (∫ x,completedSixScore (G.run (phy x)) ∂μ)=
      ∫ x,completedIndicator (E.run (log x)).2*(∑ u∈J,ψ u x) ∂μ at he
    rw [hg] at he
    exact he.trans (integral_congr_ae (Filter.Eventually.of_forall hj))
  calc
    _ ≤ |(∫ x,φ x ∂μ)-(∫ x,trueDone.indicator φ x ∂μ)| +
      |(∫ x,trueDone.indicator φ x ∂μ)-∑ u∈J,(∫ x,ψ u x ∂μ)| := abs_sub_le _ _ _
    _ ≤ (μ trueBad).toReal+∑ u∈J,(μ (effBad u)).toReal := by
      apply add_le_add hA
      rw [hClean,←Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun u _=>?_))
      simpa only [abs_sub_comm] using hB u

end
end JSP960.TrueFourCycle
