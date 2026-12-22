module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgePartitionIntegral
public import TrueFourCycleNativeOwnedTrueIntegral
public import TrueFourCycleNativeLateGenuineCanonicalSix
@[expose] public section

/-! Exact physical to capped comparison on the single common raw
depth gate. No fullness of the augmented catalogue is assumed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def openWedgeRawSmall {g : Graph} {os : List Offer} {B m : ℕ}
    (hi : ∀ U∈os,Eligible g U) (seed : Finset Edge) (seen : Finset ℕ)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Unit g os B) (t : Fin 3→ℝ) : Set (RealKeys os Bool→ℝ) :=
  {x | (extraSnapshot (actualPresentation Unit g os B hi) seed seen
      (mixedTrace (actualPresentation Unit g os B hi) q
        (List.ofFn (trueRawSixJob phys p r t x)))).card≤1}

theorem measurable_open_wedge_raw_small {g : Graph} {os : List Offer} {B m : ℕ}
    (hi : ∀ U∈os,Eligible g U) (seed : Finset Edge) (seen : Finset ℕ)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Unit g os B) (t : Fin 3→ℝ) :
    MeasurableSet (openWedgeRawSmall hi seed seen phys p q r t) := by
  have h := (measurableSet_native_six_excess hi phys.symm (phys p) (r 0) (r 1) (r 2)
    (t 0) (t 1) (t 2) q seed seen (·≤1)).preimage (nativeFin2TapeEquiv os).measurable
  simpa only [Set.preimage_ofPred_eq,nativeFin2TapeEquiv_apply,openWedgeRawSmall,
    true_raw_six_jobs_are_canonical hi phys p r t] using h

theorem bounded_two_stage_score_discard {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (f a : X→ℝ) (hf : Measurable f) (ha : Measurable a)
    (hFb : ∀ x,|f x|≤1) (hAb : ∀ x,|a x|≤1)
    (raw small dirty : Set X) (hr : MeasurableSet raw) (hs : MeasurableSet small)
    (he : ∀ᵐ x ∂ν,x∈raw→a x=f x)
    (hCover : ∀ x,x∈raw→x∉small→a x≠0→x∈dirty) :
    |(∫ x,f x ∂ν)-(∫ x,small.indicator a x ∂ν)|≤
      (ν (rawᶜ∪dirty)).toReal+(ν rawᶜ).toReal := by
  classical
  let clean := raw∩small
  have hOuter : ∀ᵐ x ∂ν,x∉clean→f x≠0→x∈rawᶜ∪dirty := by
    filter_upwards [he] with x hx hBad hNZ
    by_cases hR : x∈raw
    · exact Or.inr (hCover x hR (fun hS=>hBad ⟨hR,hS⟩) (fun hz=>hNZ ((hx hR).symm.trans hz)))
    · exact Or.inl hR
  have hCut := integral_signed_discard_by_outer_mass ν f hf hFb clean (rawᶜ∪dirty)
    (hr.inter hs) hOuter
  have hEq : ∀ᵐ x ∂ν,clean.indicator f x=raw.indicator (small.indicator a) x := by
    filter_upwards [he] with x hx
    by_cases hR : x∈raw <;> by_cases hS : x∈small <;> simp [clean,hR,hS,hx]
  rw [integral_congr_ae hEq] at hCut
  have hA : Measurable (small.indicator a) := ha.indicator hs
  have hB (x) : |small.indicator a x|≤1 := by
    by_cases hx : x∈small
    · simpa only [Set.indicator_of_mem hx] using hAb x
    · simp [Set.indicator_of_notMem hx]
  have hLoss := integral_signed_discard_by_outer_mass ν (small.indicator a) hA hB raw rawᶜ hr
    (Filter.Eventually.of_forall (fun _ hb _=>hb))
  calc
    _ ≤ |(∫ x,f x ∂ν)-(∫ x,raw.indicator (small.indicator a) x ∂ν)|+
        |(∫ x,raw.indicator (small.indicator a) x ∂ν)-(∫ x,small.indicator a x ∂ν)| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        ((∫ x,f x ∂ν)-(∫ x,raw.indicator (small.indicator a) x ∂ν))
        ((∫ x,raw.indicator (small.indicator a) x ∂ν)-(∫ x,small.indicator a x ∂ν))
    _ ≤ _ := add_le_add hCut (by simpa only [abs_sub_comm] using hLoss)

set_option maxHeartbeats 16500000 in
theorem actual_open_wedge_raw_capped_discard {g : Graph} {os : List Offer} {B m : ℕ}
    (hi : ∀ U∈os,Eligible g U) (hg : g.Nodup) (hos : os.Nodup)
    (seed : Finset Edge) (seen : Finset ℕ) (phys : OfferType os≃Fin m)
    (p : OfferType os) (q : ℕ) (e : Fin 3→HostEdge g) (t : Fin 3→ℝ) (ht : ∀ j,t j≤1)
    (dirty : Set (RealKeys os Bool→ℝ)) :
    let r (j : Fin 3) : Call Unit g os B := nativeTerminalRoot B (e j)
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let F (j : Fin 3) := physicalRootFunction phys.symm g (e j).val (t j)
    let f (x : RealKeys os Bool→ℝ) :=
      activePassiveBrace (phys p) (F 0) (F 1) (F 2) (braceTape phys.symm (nativeFin2Tape x))
    let raw : Set (RealKeys os Bool→ℝ) := {x | seedSixRaw os q (nativeFin2Tape x)}
    let small := openWedgeRawSmall hi seed seen phys p q r t
    (∀ x,x∈raw→x∉small→literalNativeRawSixMark phys p q r t x≠0→x∈dirty) →
    |(∫ x,f x ∂ν)-(∫ x,small.indicator (literalNativeRawSixMark phys p q r t) x ∂ν)|≤
      (ν (rawᶜ∪dirty)).toReal+(ν rawᶜ).toReal := by
  classical
  intro r ν F f raw small hCover
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hTape : Measurable (nativeFin2Tape (os:=os)) := by
    rw [show nativeFin2Tape (os:=os) = ⇑(nativeFin2TapeEquiv os) from
      (funext (nativeFin2TapeEquiv_apply os)).symm]
    exact (nativeFin2TapeEquiv os).measurable
  have hF : Measurable f := ((measurable_activePassiveBrace (phys p) (F 0) (F 1) (F 2)
    (measurable_physicalRootFunction ..) (measurable_physicalRootFunction ..)
    (measurable_physicalRootFunction ..)).comp (braceTape_preserving phys.symm clockMeasure).measurable).comp
    hTape
  have hFb (x) : |f x|≤1 :=
    active_passive_brace_abs_one (phys p) (F 0) (F 1) (F 2) _
      (physicalRootFunction_is_bit _ _ _ _) (physicalRootFunction_is_bit _ _ _ _) (physicalRootFunction_is_bit _ _ _ _)
  have hRawM : MeasurableSet raw :=
    (measurableSet_seedSixRaw os q).preimage hTape
  have hSmallM : MeasurableSet small := measurable_open_wedge_raw_small hi seed seen phys p q r t
  have hn : ∀ᵐ x ∂ν,∀ (j : Fin 3) (z : RealKeys os Bool),x z≠t j :=
    Filter.eventually_all.mpr (fun j=>Filter.eventually_all.mpr (fun z=>
      Measure.ae_eval_ne (fun _ : RealKeys os Bool=>clockMeasure) z (t j)))
  have he : ∀ᵐ x ∂ν,x∈raw→literalNativeRawSixMark phys p q r t x=f x := by
    filter_upwards [iid_clock_coordinates_unit (I:=RealKeys os Bool),hn] with x hx hN hR
    have hPhys := native_seed_marked_brace_eq_physical (B:=B) hi hg hos phys.symm (phys p) e t ht
      (nativeFin2Tape x) hR (fun z=>(hx _).2) (fun j z=>hN j _)
    rw [literal_native_raw_mark_eq_capped_brace hi]
    exact hPhys
  exact bounded_two_stage_score_discard ν f _ hF
    (literal_native_raw_six_mark_measurable phys p q r t) hFb
    (literal_native_raw_six_mark_abs_one phys p q r t) raw small dirty hRawM hSmallM he hCover

end
end JSP960.TrueFourCycle
