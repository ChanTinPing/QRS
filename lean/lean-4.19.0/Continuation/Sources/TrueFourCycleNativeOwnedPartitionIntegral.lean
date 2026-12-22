module

public import TrueFourCycleNativeFiniteOwnedPartition
@[expose] public section

/-! The genuine finite partition may be integrated on the original
two iid physical arrays. Every ownership cell is exactly the old
enrollment test on a stopped original readout, which is measurable
even though the declaration's geometric test involves a ledger. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

def nativeOwnedCellRawScore
    (hinit : ∀ U∈os,Eligible g U) (T : Offer) (first : Edge) (F : OwnedMarkedCore)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) : ℝ := by
  classical
  let P := actualPresentation Root g os B hinit
  let S := F.support T
  let seed := within S g.toFinset
  let ban := os.toFinset.filter (fun U=>faceEdges U⊆seed)
  exact if F.valid T g first then originalOwnedRawCore hinit seed S ban phys p q r t
    (fun z=>S⊆advance P (faceVerts T) z) x else 0

set_option maxHeartbeats 16500000 in
theorem native_owned_cell_raw_score_eq_original_cell
    (hinit : ∀ U∈os,Eligible g U) (T : Offer) (first : Edge) (F : OwnedMarkedCore)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hFoc : ∀ j,coversFocus (faceVerts T) (physicalCall (r j)).focus) :
    let P := actualPresentation Root g os B hinit
    let full := mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x))
    nativeOwnedCellRawScore hinit T first F phys p q r t x=
      signedEventCut (F.owns T first P full) (literalNativeRawSixMark phys p q r t x) := by
  classical
  intro P full
  let S := F.support T
  let seed := within S g.toFinset
  let ban := os.toFinset.filter (fun U=>faceEdges U⊆seed)
  let Js := sixGroupedPhysicalStages phys p r t
  let U := scopedCatalogueAnswerHistory catalog seed ban q Js
  let y : ScopeKeys g os B ban Bool→ℝ := x∘scopedReplayClockPhysical ban
  unfold nativeOwnedCellRawScore
  dsimp only
  by_cases hv : F.valid T g first
  · rw [ite_eq_left hv]
    have hC : Chronology P S full := by
      apply mixedTrace_chronology P q _ S
      intro J hJ
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
      exact (hFoc (sixSelectorRoot i)).mono (OwnedMarkedCore.seed_subset hv)
    have hU : (U.run y).1=full := by
      change (U.run y).1=mixedTrace (actualPresentation Root g os B hinit) q
        (List.ofFn (trueRawSixJob phys p r t x))
      unfold U
      rw [←trueRawSixJobs_eq_scoped_physical_pullback seed ban phys p r t x,
        ←scopedTimedHistory_run_is_actual_mixed hinit seed ban q Js y,
        ←scopedCatalogueHistory_native seed ban q Js,←scoped_catalogue_answer_history_erase catalog seed ban q Js,
        mapOutcome_run]
    have hScore := owned_raw_stop_eq_complete_raw_cell P hHost U y seed S (faceVerts T)
      (hU.symm ▸ hC) hCanon rfl
    unfold originalOwnedRawCore
    rw [hScore,hU,←literal_raw_six_mark_is_scoped seed ban phys p q r t x]
    by_cases hN : S⊆advance P (faceVerts T) full <;>
      by_cases hClear : extraSnapshot P seed S full=∅ <;>
      simp [OwnedMarkedCore.owns,S,seed,hv,hN,hClear,signedEventCut]
  · rw [ite_eq_right hv]
    exact (signedEventCut_false (fun h=>hv h.1) _).symm

theorem native_owned_cell_raw_score_measurable [Fintype Root]
    (hinit : ∀ U∈os,Eligible g U) (T : Offer) (first : Edge) (F : OwnedMarkedCore)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) :
    Measurable (nativeOwnedCellRawScore hinit T first F phys p q r t) := by
  classical
  by_cases hv : F.valid T g first
  · have hFn : nativeOwnedCellRawScore hinit T first F phys p q r t =
        originalOwnedRawCore hinit (within (F.support T) g.toFinset) (F.support T)
          (os.toFinset.filter (fun U=>faceEdges U⊆within (F.support T) g.toFinset)) phys p q r t
          (fun z=>F.support T⊆advance (actualPresentation Root g os B hinit) (faceVerts T) z) := by
        funext x
        simp only [nativeOwnedCellRawScore,ite_eq_left hv]
    rw [hFn]
    exact original_owned_raw_core_measurable hinit _ _ _ phys p q r t _
  · have hFn : nativeOwnedCellRawScore hinit T first F phys p q r t = fun _ => 0 := by
      funext x
      simp only [nativeOwnedCellRawScore,ite_eq_right hv]
    rw [hFn]
    exact measurable_const

theorem literal_native_raw_six_mark_abs_one
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    |literalNativeRawSixMark phys p q r t x|≤1 := by
  unfold literalNativeRawSixMark
  rw [signedSixReadout_ofFn]
  generalize hb : (fun j : Fin 6 =>
    let Y := trueRawSixJob phys p r t x j
    (timed Y.get catalog nextCall q Y.root Y.cutoff).2)=b
  clear hb
  unfold sixSignedScore
  cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> cases b 4 <;> cases b 5 <;>
    norm_num [pathBoolWeight]

set_option maxHeartbeats 22000000 in
theorem literal_native_capped_six_integral_is_owned_cells [Fintype Root]
    (hinit : ∀ U∈os,Eligible g U) (T : Offer)
    (phys : OfferType os≃Fin m) (q n : ℕ) (hB : 0<B) (hQ : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (a : Fin 3→HostEdge g) (tag : Fin 3→Root) (hR : ∀ j,r j=rootCall (tag j) {a j})
    (hA : Function.Injective a) (hOrigin : ∀ j,(a j).val∈faceEdges T)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (hComplete : ∀ U : Offer,faceEdges U⊆g.toFinset→U≠T→U∈os) :
    let P := actualPresentation Root g os B hinit
    let full (p : OfferType os) (x : RealKeys os Bool→ℝ) :=
      mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x))
    let mark (p : OfferType os) := literalNativeRawSixMark phys p q r t
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (∫ x,∑ p : OfferType os,
        signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T) (full p x)).card≤1) (mark p x) ∂ν) =
    ∑ F∈nativeOwnedCoreRoster n q,∑ p : OfferType os,
      ∫ x,nativeOwnedCellRawScore hinit T (a 0).val F phys p q r t x ∂ν := by
  classical
  intro P full mark ν
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hFoc (j : Fin 3) : coversFocus (faceVerts T) (physicalCall (r j)).focus := by
    rw [hR]
    intro e he
    have hE : e=(a j).val := by simpa [rootCall,physicalCall,physicalFocus] using he
    exact hE.symm ▸ face_edge_endpoints (hOrigin j)
  let score (F) (p) := nativeOwnedCellRawScore hinit T (a 0).val F phys p q r t
  have hCell (F) (p) (x) := native_owned_cell_raw_score_eq_original_cell hinit T (a 0).val F
    phys p q r t x hHost hCanon hFoc
  have hI (F) (p) : Integrable (score F p) ν := by
    apply integrate_bounded_real ν (native_owned_cell_raw_score_measurable hinit T (a 0).val F phys p q r t) 1
    intro x
    rw [hCell F p x]
    by_cases h : F.owns T (a 0).val P (full p x)
    · rw [signedEventCut_true h]; exact literal_native_raw_six_mark_abs_one phys p q r t x
    · change |signedEventCut (F.owns T (a 0).val P (full p x)) (mark p x)|≤1
      rw [signedEventCut_false h]
      norm_num
  have hExact (x : RealKeys os Bool→ℝ) :
      (∑ F∈nativeOwnedCoreRoster n q,∑ p : OfferType os,score F p x)=
      ∑ p : OfferType os,
        signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T) (full p x)).card≤1) (mark p x) := by
    simp_rw [score,hCell]
    exact literal_native_capped_signed_six_partition hinit T phys q n hB hQ r t x a tag hR hA hOrigin
      hHost hCanon hBound hSeed hEnabled hComplete
  simp_rw [←hExact]
  rw [integral_finsetSum _ (fun F _=>integrable_finsetSum _ (fun p _=>hI F p))]
  exact Finset.sum_congr rfl (fun F _=>integral_finsetSum _ (fun p _=>hI F p))

end
end JSP960.TrueFourCycle
