module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeCappedPartition
public import TrueFourCycleNativeOwnedPartitionIntegral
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

def nativeOpenWedgeCellRawScore
    (hinit : ∀ U∈os,Eligible g U) (T : Offer) (v : ℕ) (first fake : Edge) (F : OpenWedgeChartCore)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) : ℝ := by
  classical
  let P := actualPresentation Root g os B hinit
  let S := F.support v
  let seed := within S g.toFinset
  let ban := os.toFinset.filter (fun U=>faceEdges U⊆seed)
  exact if F.valid T g v first fake then originalOwnedRawCore hinit seed S ban phys p q r t
    (fun z=>S⊆advance P (faceVerts T) z) x else 0

set_option maxHeartbeats 16500000 in
theorem native_open_wedge_cell_raw_score_eq_original_cell
    (hinit : ∀ U∈os,Eligible g U) (T : Offer) (v : ℕ) (first fake : Edge) (F : OpenWedgeChartCore)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hFoc : ∀ j,coversFocus (faceVerts T) (physicalCall (r j)).focus) :
    let P := actualPresentation Root g os B hinit
    let full := mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x))
    nativeOpenWedgeCellRawScore hinit T v first fake F phys p q r t x=
      signedEventCut (F.owns T v first fake P full) (literalNativeRawSixMark phys p q r t x) := by
  classical
  intro P full
  let S := F.support v
  let seed := within S g.toFinset
  let ban := os.toFinset.filter (fun U=>faceEdges U⊆seed)
  let Js := sixGroupedPhysicalStages phys p r t
  let U := scopedCatalogueAnswerHistory catalog seed ban q Js
  let y : ScopeKeys g os B ban Bool→ℝ := x∘scopedReplayClockPhysical ban
  unfold nativeOpenWedgeCellRawScore
  dsimp only
  by_cases hv : F.valid T g v first fake
  · rw [ite_eq_left hv]
    have hC : Chronology P S full := by
      apply mixedTrace_chronology P q _ S
      intro J hJ
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
      apply (hFoc (sixSelectorRoot i)).mono
      rw [hv.2.2.1]
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Fin.last F.len,Finset.mem_univ _,rfl⟩)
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
      simp [OpenWedgeChartCore.owns,S,seed,hv,hN,hClear,signedEventCut]
  · rw [ite_eq_right hv]
    exact (signedEventCut_false (fun h=>hv h.1) _).symm

theorem native_open_wedge_cell_raw_score_measurable [Fintype Root]
    (hinit : ∀ U∈os,Eligible g U) (T : Offer) (v : ℕ) (first fake : Edge) (F : OpenWedgeChartCore)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) :
    Measurable (nativeOpenWedgeCellRawScore hinit T v first fake F phys p q r t) := by
  classical
  by_cases hv : F.valid T g v first fake
  · have hFn : nativeOpenWedgeCellRawScore hinit T v first fake F phys p q r t =
      originalOwnedRawCore hinit (within (F.support v) g.toFinset) (F.support v)
        (os.toFinset.filter (fun U=>faceEdges U⊆within (F.support v) g.toFinset)) phys p q r t
        (fun z=>F.support v⊆advance (actualPresentation Root g os B hinit) (faceVerts T) z) := by
        funext x
        simp only [nativeOpenWedgeCellRawScore,ite_eq_left hv]
    rw [hFn]
    exact original_owned_raw_core_measurable hinit _ _ _ phys p q r t _
  · have hFn : nativeOpenWedgeCellRawScore hinit T v first fake F phys p q r t = fun _ => 0 := by
      funext x
      simp only [nativeOpenWedgeCellRawScore,ite_eq_right hv]
    rw [hFn]
    exact measurable_const

set_option maxHeartbeats 22000000 in
theorem literal_native_open_wedge_capped_six_integral_is_owned_cells [Fintype Root]
    (hinit : ∀ U∈os,Eligible g U) (T : Offer) (v a c : ℕ)
    (hvA : v≠a) (hvC : v≠c) (haC : a≠c) (hT : faceVerts T={v,a,c})
    (hNo : ∀ U∈os,edge a c∉faceEdges U)
    (ban : Finset Offer) (phys : OfferType os≃Fin m) (q n : ℕ) (hB : 0<B) (hQ : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hPool : ∀ U : Offer,faceEdges U⊆g.toFinset→edge a c∉faceEdges U→U∈os)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (seedTag : Fin 3→SeedTag (faceEdges T)) (hTag : ∀ j : Fin 3,j≠0→seedTag 0≠seedTag j)
    (hFoc : ∀ j,(physicalCall (r j)).focus={(seedTag j).val})
    (hScope : ∀ j,coversFocus (faceVerts T) (physicalCall (r j)).focus)
    (e : Fin 3→HostEdge g) (tag : Fin 3→Root) (hR : ∀ j,r j=rootCall (tag j) {e j})
    (he₀ : (e 0).val=edge v a) (he₁ : (e 1).val=edge v c) (he₂ : (e 2).val=edge a c) :
    let P := actualPresentation Root g os B hinit
    let full (p : OfferType os) (x : RealKeys os Bool→ℝ) :=
      mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x))
    let mark (p : OfferType os) := literalNativeRawSixMark phys p q r t
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (∫ x,∑ p : OfferType os,
        signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T) (full p x)).card≤1) (mark p x) ∂ν) =
    ∑ F∈nativeOpenWedgeOwnerRoster n q,∑ p : OfferType os,
      ∫ x,nativeOpenWedgeCellRawScore hinit T v (edge v a) (edge a c) F phys p q r t x ∂ν := by
  classical
  intro P full mark ν
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  let score (F) (p) := nativeOpenWedgeCellRawScore hinit T v (edge v a) (edge a c) F phys p q r t
  have hCell (F) (p) (x) := native_open_wedge_cell_raw_score_eq_original_cell hinit T v (edge v a) (edge a c) F
    phys p q r t x hHost hCanon hScope
  have hI (F) (p) : Integrable (score F p) ν := by
    apply integrate_bounded_real ν (native_open_wedge_cell_raw_score_measurable hinit T v (edge v a) (edge a c) F phys p q r t) 1
    intro x
    rw [hCell F p x]
    by_cases h : F.owns T v (edge v a) (edge a c) P (full p x)
    · rw [signedEventCut_true h]; exact literal_native_raw_six_mark_abs_one phys p q r t x
    · change |signedEventCut (F.owns T v (edge v a) (edge a c) P (full p x)) (mark p x)|≤1
      rw [signedEventCut_false h]
      norm_num
  have hExact (x : RealKeys os Bool→ℝ) :
      (∑ F∈nativeOpenWedgeOwnerRoster n q,∑ p : OfferType os,score F p x)=
      ∑ p : OfferType os,
        signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T) (full p x)).card≤1) (mark p x) := by
    simp_rw [score,hCell]
    have h := genuine_open_wedge_capped_fiber_partition hinit T v a c hvA hvC haC hT hNo
      ban phys q n hB hQ r t hHost hCanon hBound hPool hSeed hEnabled seedTag hTag hFoc
      hScope e tag hR he₀ he₁ he₂ x
    simp_rw [←literal_raw_six_ledger_is_scoped hinit (faceEdges T) ban phys,
      ←literal_raw_six_mark_is_scoped (faceEdges T) ban phys] at h
    exact h
  simp_rw [←hExact]
  rw [integral_finsetSum _ (fun F _=>integrable_finsetSum _ (fun p _=>hI F p))]
  exact Finset.sum_congr rfl (fun F _=>integral_finsetSum _ (fun p _=>hI F p))

end
end JSP960.TrueFourCycle
