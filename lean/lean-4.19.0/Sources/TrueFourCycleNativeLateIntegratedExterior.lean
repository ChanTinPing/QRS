module

public import TrueFourCycleNativeLateFiberIntegral
public import TrueFourCycleNativeLateLongNamedEffective
@[expose] public section

/-! Converting the proved stopped-exterior probabilities to the
signed error of one declared core. The stop is in the same six
sweeps used in the exact raw/logical fiber correspondence. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

def effectiveCoreExteriorEvent
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (u : EffectiveScopedBase g os B ban) : Set (ScopeKeys g os B ban Bool→ℝ) :=
  match u with
  | .inl y => namedEffectiveStoppedBraceLoss hinit seed seen ban phys localOrd q r t y
  | .inr y => ordinaryEffectiveStoppedBraceLoss hinit seed seen ban phys localOrd q r t (.inr y)

set_option maxHeartbeats 22000000 in
theorem declared_core_clean_raw_fiber_integral_error_le_effective_exterior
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
    let G := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let X : Finset (EffectiveScopedBase g os B ban) := Finset.univ.filter (fun z=>raw z=T)
    let ν : Measure (Tape Q K ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let μ : Measure (Q→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    |(∫ x : Tape Q K ℝ,completedSixScore (G.run (fun a=>x (.inr (scopedReplayClockPhysical ban a)))) ∂ν) -
        ∑ u∈X,∫ y,activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num y) ∂μ|≤
      ∑ u∈X,(μ (effectiveCoreExteriorEvent hinit seed seen ban phys localOrd q r t u)).toReal := by
  classical
  intro Q K raw num Js P guard G f X ν μ
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban q Js).stopAtMarkerGuard guard []
  let score (u : EffectiveScopedBase g os B ban) (y : Q→ℝ) :=
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num y)
  let Left (x : Tape Q K ℝ) : Q→ℝ := fun a=>x (.inl a)
  have hL : MeasurePreserving Left ν μ :=
    clock_marginal_embedding clockMeasure ⟨Sum.inl,Sum.inl_injective⟩
  let bad : Set (Q→ℝ) := {y | ∃ a,(E.run y).2=.inr a}
  have hb : MeasurableSet bad := by
    have hE := scoped_catalogue_answer_history_observable (logicalEffectiveCatalog ban) seed ban q Js
      (fun x : Q→ℝ=>x) (fun _=>measurable_pi_apply _)
    have hS := (marker_guard_preserves_fibers guard id [] _ hE).event (fun w=>∃ z,w.2=.inr z)
    convert hS using 1
    ext y
    change (∃ z,(E.run y).2=.inr z)↔∃ z,(E.observedRun y).2=.inr z
    rw [congrArg Prod.snd (observed_run_markers_eq_actual E y)]
  have hM (u) : Measurable (score u) :=
    (measurable_activePassiveBrace (num u) _ _ _
      (measurable_routedBraceScore ..) (measurable_routedBraceScore ..)
      (measurable_routedBraceScore ..)).comp (measurable_pi_lambda _ (fun _=>measurable_pi_apply _))
  have hF (j : Fin 3) (ys : Fin d→ℝ) : f j ys=0 ∨ f j ys=1 := by
    unfold f routedBraceScore
    cases routedBraceBit ban num q (r j) (t j) ys <;> simp [pathBoolWeight]
  have hBound (u) (y) : |score u y|≤1 :=
    active_passive_brace_abs_one (num u) _ _ _ _ (hF 0) (hF 1) (hF 2)
  have hI (u) : Integrable (score u) μ := integrate_bounded_real μ (hM u) 1 (hBound u)
  have hSrc := actual_clean_raw_brace_integral_eq_grouped_fiber_with_same_stop hinit seed seen ban
    hCanon hAll hBan phys localOrd T q hLen hCap r t hFocus hStart hSup
  change |(∫ x : Tape Q K ℝ,completedSixScore (G.run (fun a=>x (.inr (scopedReplayClockPhysical ban a)))) ∂ν) -
    ∑ u∈X,∫ y,score u y ∂μ|≤_
  rw [hSrc]
  change |(∫ x : Tape Q K ℝ,completedIndicator (E.run (Left x)).2 * ∑ u∈X,score u (Left x) ∂ν) -
    ∑ u∈X,∫ y,score u y ∂μ|≤_
  have hEq : (fun y=>completedIndicator (E.run y).2 * ∑ u∈X,score u y)=
      fun y=>∑ u∈X,badᶜ.indicator (score u) y := by
    funext y
    rcases hy : (E.run y).2 with bits|a
    · have hN : y∈badᶜ := by
        rintro ⟨a,ha⟩
        rw [hy] at ha
        cases ha
      simp only [completedIndicator,hy,one_mul,Set.indicator_of_mem hN]
    · have hN : y∉badᶜ := fun h=>h ⟨a,hy⟩
      simp only [completedIndicator,hy,zero_mul,Set.indicator_of_not_mem hN,Finset.sum_const_zero]
  have hMeas : Measurable (fun y=>completedIndicator (E.run y).2 * ∑ u∈X,score u y) := by
    rw [hEq]
    exact Finset.measurable_sum _ (fun u _=>(hM u).indicator hb.compl)
  have hPush := integral_map hL.aemeasurable
    (hMeas.aestronglyMeasurable : AEStronglyMeasurable _ (Measure.map Left ν))
  rw [hL.map_eq,hEq] at hPush
  rw [←hPush,integral_finset_sum _ (fun u _=>(hI u).indicator hb.compl),←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro u hu
  have hRaw : raw u=T := (Finset.mem_filter.mp hu).2
  have hDecomp : (∫ y,badᶜ.indicator (score u) y ∂μ) - (∫ y,score u y ∂μ) =
      -(∫ y,bad.indicator (score u) y ∂μ) := by
    have hP : (fun y=>badᶜ.indicator (score u) y+bad.indicator (score u) y)=score u := by
      funext y
      by_cases hy : y∈bad <;> simp [hy]
    have hh := integral_add ((hI u).indicator hb.compl) ((hI u).indicator hb)
    rw [hP] at hh
    linarith
  rw [hDecomp,abs_neg]
  have hSupp := abs_integral_guarded_bit_by_support μ bad hb (score u) (hM u) (hBound u)
  have hSet : bad∩{y | score u y≠0}=effectiveCoreExteriorEvent hinit seed seen ban phys localOrd q r t u := by
    unfold bad E Js
    rw [←hRaw]
    cases u <;> rfl
  exact hSupp.trans_eq (congrArg (fun A=>(μ A).toReal) hSet)

end
end JSP960.TrueFourCycle
