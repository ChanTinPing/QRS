module

public import BookJointSurvivalNumberedPay
@[expose] public section

/-! Calibration is needed only on the support of the physical core clocks.
The window is retrofitted by an a.e. event equality, not by extending a
positive-time formula into impossible negative/late clock values. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival
open Timeline FirstRead MeasureTheory Set
open scoped BigOperators ENNReal

theorem fixed_chain_certificate_mass_on
    {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    {Addr : J → Type*} [∀ j, Fintype (Addr j)] [DecidableEq (Σ j, Addr j)]
    {N : ℕ} (lengths : Fin N → ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (program : CoreTimeArray lengths → (j : J) → Program (Addr j) ℝ Bool)
    (checks : List J) (hAll : ∀ j, j ∈ checks)
    (kind : (Σ j, Addr j) → K)
    (F : Set (CoreTimeArray lengths × Tape (Σ j, Addr j) K ℝ))
    (hF : MeasurableSet F)
    (hT : ∀ u j, MeasurableFibers (fun (x : Tape (Σ j, Addr j) K ℝ) =>
      (program u j).run (fun c => x (.inr (kind ⟨j,c⟩)))))
    (hP : ∀ u j, MeasurableFibers (fun (x : Addr j → ℝ) => (program u j).run x))
    (hTrue : ∀ z ∈ F, ∀ j,
      ((program z.1 j).run (fun c => z.2 (.inr (kind ⟨j,c⟩)))).2 = true)
    (hWords : ∀ z ∈ F,
      let words := fun j => (((program z.1 j).run (fun c => z.2 (.inr (kind ⟨j,c⟩)))).1).map
        (fun c => kind ⟨j,c⟩)
      (∀ j, (words j).Nodup) ∧ ∀ j k, j ≠ k → (words j).Disjoint (words k))
    (β : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hPos : (∫⁻ t, w t ∂μ) ≠ 0) (hFin : (∫⁻ t, w t ∂μ) < ⊤)
    (W : Set ℝ) (hWin : ∀ z ∈ F, ∀ j i, z.1 j i ∈ W)
    (hOrder : ∀ z ∈ F, ∀ j, StrictMono (z.1 j))
    (hPriv : ∀ u, (∀ j, StrictMono (u j)) → (∀ j i, u j i ∈ W) →
      (∏ j, PriorityClockLaw.clockMeasure μ {x : Addr j → ℝ | ((program u j).run x).2 = true})
      ≤ β * ∏ j, ∏ i, w (u j i)) :
    ((coreTimeMeasure μ lengths).prod (PriorityClockLaw.clockMeasure μ)) F ≤
      β * ∏ j, (∫⁻ t, w t ∂μ)^(lengths j) * ((lengths j).factorial : ℝ≥0∞)⁻¹ := by
  let ν : Measure (Tape (Σ j, Addr j) K ℝ) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν := by
    unfold ν PriorityClockLaw.clockMeasure
    infer_instance
  let : SFinite ν := inferInstance
  apply multiple_chain_clock_mass μ ν lengths w hw hPos hFin hF β
  · intro u hNo
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hNo (hOrder (u,x) hx)
  · intro u hU
    by_cases hW : ∀ j i, u j i ∈ W
    · exact (fixed_assay_certificate_clock_bound μ (program u) checks hAll kind
        (Prod.mk u ⁻¹' F) (hT u) (hP u) (fun x hx => hTrue _ hx)
        (fun x hx => hWords _ hx)).trans (hPriv u hU hW)
    · have hEmpty : Prod.mk u ⁻¹' F = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun x hx => hW (hWin (u,x) hx))
      rw [hEmpty,measure_empty]
      exact bot_le


section Physical
variable {I J : Type*} [Fintype I] [Fintype J]
variable {Addr : J → Type*} [∀ j, Fintype (Addr j)]
theorem physical_fixed_certificate_upper_on
    [DecidableEq (Σ j, Addr j)] {N : ℕ} (lengths : Fin N → ℕ)
    (key : (Σ j, Fin (lengths j)) ↪ I)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (children : (j : J) → Addr j → List (Addr j))
    (roots : (j : J) → List (Addr j)) (depth : J → ℕ)
    (cut : J → CoreTimeArray lengths → ℝ) (hCut : ∀ j, Measurable (cut j))
    (kind : (Σ j, Addr j) → freeIndices key)
    (W : Set ℝ) (hW : MeasurableSet W)
    (cert : Set (I → ℝ))
    (hNec : ∀ x ∈ cert,
      let y := physicalReplay lengths key x
      (∀ j, StrictMono (y.1 j)) ∧ (∀ j i, y.1 j i ∈ W) ∧ certifiedFiber
        (fun j (z : CoreTimeArray lengths × (freeIndices key → ℝ)) =>
          (Eager.scanner (children j) (depth j) (cut j z.1) (roots j)).run
            (fun a => z.2 (kind ⟨j,a⟩))) kind y)
    (β : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hPos : (∫⁻ t, w t ∂μ) ≠ 0) (hFin : (∫⁻ t, w t ∂μ) < ⊤)
    (hPriv : ∀ u, (∀ j, StrictMono (u j)) → (∀ j i, u j i ∈ W) →
      (∏ j, PriorityClockLaw.clockMeasure μ {x : Addr j → ℝ |
        ((Eager.scanner (children j) (depth j) (cut j u) (roots j)).run x).2 = true})
        ≤ β * ∏ j, ∏ i, w (u j i)) :
    PriorityClockLaw.clockMeasure μ cert ≤
      β * ∏ j, (∫⁻ t, w t ∂μ)^(lengths j) * ((lengths j).factorial : ℝ≥0∞)⁻¹ := by
  classical
  let Y := CoreTimeArray lengths
  let K := freeIndices key
  let P : Y → (j : J) → Program (Addr j) ℝ Bool := fun u j =>
    Eager.scanner (children j) (depth j) (cut j u) (roots j)
  let F : Set (Y × (K → ℝ)) := {z | (∀ j, StrictMono (z.1 j)) ∧ (∀ j i, z.1 j i ∈ W) ∧
    certifiedFiber (fun j (u : Y × (K → ℝ)) =>
      (P u.1 j).run (fun a => u.2 (kind ⟨j,a⟩))) kind z}
  have hFS : MeasurableSet {z : Y × (K → ℝ) | (∀ j, StrictMono (z.1 j)) ∧
      certifiedFiber (fun j (u : Y × (K → ℝ)) =>
        (P u.1 j).run (fun a => u.2 (kind ⟨j,a⟩))) kind z} :=
    replay_certificate_measurable lengths kind children roots depth cut hCut
  have hWin : MeasurableSet {z : Y × (K → ℝ) | ∀ j i, z.1 j i ∈ W} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => hW.preimage
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))
  have hF : MeasurableSet F := by
    convert hFS.inter hWin using 1
    ext z
    simp only [F,Set.mem_inter_iff,Set.mem_ofPred_eq]
    tauto
  let π : Tape (Σ j, Addr j) K ℝ → (K → ℝ) := fun x k => x (.inr k)
  let η : Y × Tape (Σ j, Addr j) K ℝ → Y × (K → ℝ) := fun z => (z.1,π z.2)
  have hπ : MeasurePreserving π (PriorityClockLaw.clockMeasure μ) (PriorityClockLaw.clockMeasure μ) :=
    clock_marginal_embedding μ ⟨Sum.inr,Sum.inr_injective⟩
  let ξ : Measure Y := coreTimeMeasure μ lengths
  let : IsProbabilityMeasure ξ := by
    unfold ξ coreTimeMeasure
    infer_instance
  let ν : Measure (K → ℝ) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν := by
    unfold ν PriorityClockLaw.clockMeasure
    infer_instance
  let ν' : Measure (Tape (Σ j, Addr j) K ℝ) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν' := by
    unfold ν' PriorityClockLaw.clockMeasure
    infer_instance
  have hη : MeasurePreserving η (ξ.prod ν') (ξ.prod ν) :=
    (MeasurePreserving.id ξ).prod hπ
  have hBase := (physicalReplay_preserving lengths key μ).measure_preimage hF.nullMeasurableSet
  calc
    _ ≤ PriorityClockLaw.clockMeasure μ ((physicalReplay lengths key) ⁻¹' F) :=
      measure_mono hNec
    _ = (ξ.prod ν) F := hBase
    _ = (ξ.prod ν') (η ⁻¹' F) := (hη.measure_preimage hF.nullMeasurableSet).symm
    _ ≤ _ := by
      apply fixed_chain_certificate_mass_on (W := W) lengths μ P Finset.univ.toList (by simp) kind
        (η ⁻¹' F) (hF.preimage hη.measurable)
      · intro u j
        exact scanner_measurable (fun (x : Tape (Σ j, Addr j) K ℝ) a => x (.inr (kind ⟨j,a⟩)))
          (fun a => measurable_pi_apply (Sum.inr (kind ⟨j,a⟩) : (Σ j, Addr j) ⊕ K))
          (children j) (depth j) (fun _ => cut j u) measurable_const (roots j)
      · intro u j
        exact scanner_measurable (fun x : Addr j → ℝ => x) (fun a => measurable_pi_apply a)
          (children j) (depth j) (fun _ => cut j u) measurable_const (roots j)
      · intro z hz
        exact hz.2.2.1
      · intro z hz
        exact hz.2.2.2
      · exact hw
      · exact hPos
      · exact hFin
      · intro z hz
        exact hz.2.1
      · intro z hz
        exact hz.1
      · exact hPriv

end Physical
end JSP960.BookJointSurvival

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open PhysicalInvocation FirstRead MeasureTheory Set
open scoped BigOperators ENNReal

set_option maxHeartbeats 900000 in
/-- Apply the physical per-shape theorem to scanners on the genuine
reduced catalogue, using only data fixed by the static plan. -/
theorem static_plan_mass_upper_on
    {J : Type*} [Fintype J] {N : ℕ} (lengths : Fin N → ℕ) {g : Graph} {os : List Offer}
    (ban : Finset Offer) (key : (Σ j, Fin (lengths j)) ↪ OfferType os)
    (hBan : ∀ T : OfferType os, T.val ∈ ban ↔ T ∈ Set.range key)
    (B D : ℕ) (t : ℝ) (slot : J → StaticAssaySlot lengths g)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (W : Set ℝ) (hW : MeasurableSet W) (cert : Set (OfferType os → ℝ))
    (hActual : ∀ x ∈ cert,
      let u := packCore lengths (fun a => x (key a))
      (∀ j, StrictMono (u j)) ∧ (∀ j i, u j i ∈ W) ∧
      certifiedFiber (Addr := fun _ : J => Address Unit g (trimOffers os ban) B)
        (fun j (_ : Unit) => (Eager.scanner (catalog ∘ nextCall) D ((slot j).cut t u)
          (catalog ((slot j).replayRoot os ban B))).run (fun a => x (thinType ban a.2)))
        (fun p => p.2.2.val) ())
    (β : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hPos : (∫⁻ v, w v ∂μ) ≠ 0) (hFin : (∫⁻ v, w v ∂μ) < ⊤)
    (hPriv : ∀ u, (∀ j, StrictMono (u j)) → (∀ j i, u j i ∈ W) →
      (∏ j, PriorityClockLaw.clockMeasure μ {x : Address Unit g (trimOffers os ban) B → ℝ |
        ((Eager.scanner (catalog ∘ nextCall) D ((slot j).cut t u)
          (catalog ((slot j).replayRoot os ban B))).run x).2 = true})
        ≤ β * ∏ j, ∏ i, w (u j i)) :
    PriorityClockLaw.clockMeasure μ cert ≤
      β * ∏ j, (∫⁻ v, w v ∂μ)^(lengths j) * ((lengths j).factorial : ℝ≥0∞)⁻¹ := by
  classical
  apply physical_fixed_certificate_upper_on lengths key μ
    (fun _ => catalog ∘ nextCall) (fun j => catalog ((slot j).replayRoot os ban B))
    (fun _ => D) (fun j => (slot j).cut t) (fun j => (slot j).measurable_cut t)
    (fun p => replayClockKind key hBan p.2) W hW cert _ β w hw hPos hFin hPriv
  intro x hx
  have hA := hActual x hx
  refine ⟨hA.1,hA.2.1,?_⟩
  exact certificate_projection_back _ _ (fun i : freeIndices key => i.val.val) _ hA.2.2


set_option maxHeartbeats 1000000 in
theorem decoded_certificate_mass_with_fixed_numbering_on
    {N : ℕ} (lengths : Fin N → ℕ) {g : Graph} {os : List Offer}
    (key : (Σ j, Fin (lengths j)) ↪ OfferType os)
    (G : LabelledPlane PhysicalShapeNode) (seed M : Finset Edge)
    (hMap : ∀ T, T ∈ G.shapeBan → ∃ a, (key a).val = T)
    (hBan : ∀ T : OfferType os, T.val ∈ G.shapeBan ↔ T ∈ Set.range key)
    (B D : ℕ) (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (W : Set ℝ) (hW : MeasurableSet W)
    (hSupport : ∀ᵐ x : OfferType os → ℝ ∂PriorityClockLaw.clockMeasure μ, ∀ a, x a ∈ W)
    (β : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hPos : (∫⁻ v,w v ∂μ) ≠ 0) (hFin : (∫⁻ v,w v ∂μ) < ⊤)
    (hStrict : ∀ x : OfferType os → ℝ, G.shapeClockOrder M (physicalTapeExtend os x) →
      ∀ j, StrictMono (fun i : Fin (lengths j) => x (key ⟨j,i⟩)))
    (hPriv : ∀ u : CoreTimeArray lengths, (∀ j, StrictMono (u j)) → (∀ j i, u j i ∈ W) →
      (∏ q : {q // q ∈ G.shapeRequests seed M},
        PriorityClockLaw.clockMeasure μ {x : Address Unit g (trimOffers os G.shapeBan) B → ℝ |
          ((shapeReplayScanner G B D
            ((clockSlotOfRequest (g := g) lengths key G seed M hMap q).cut t u) q.val).run x).2 = true})
        ≤ β * ∏ j, ∏ i, w (u j i)) :
    PriorityClockLaw.clockMeasure μ
      {x : OfferType os → ℝ | decodedCertificateGood (g := g) (os := os) G seed M D B t
        (physicalTapeExtend os x)} ≤
      β * ∏ j, (∫⁻ v, w v ∂μ)^(lengths j) * ((lengths j).factorial : ℝ≥0∞)⁻¹ := by
  classical
  let slot := clockSlotOfRequest (g := g) lengths key G seed M hMap
  let Q : Set (OfferType os → ℝ) := {x | decodedCertificateGood (g := g) (os := os)
    G seed M D B t (physicalTapeExtend os x)}
  let Qw : Set (OfferType os → ℝ) := Q ∩ {x | ∀ a : OfferType os, x a ∈ W}
  have hAE : Q =ᵐ[PriorityClockLaw.clockMeasure μ] Qw := by
    filter_upwards [hSupport] with x hx
    exact ⟨fun h => ⟨h,hx⟩,And.left⟩
  change PriorityClockLaw.clockMeasure μ Q ≤ _
  rw [measure_congr hAE]
  refine static_plan_mass_upper_on lengths G.shapeBan key hBan B D t slot μ W hW Qw ?_ β w hw hPos hFin ?_
  · intro x hx
    refine ⟨hStrict x hx.1.1,fun j i => hx.2 (key ⟨j,i⟩),?_⟩
    have hOne (q : {q // q ∈ G.shapeRequests seed M}) :
        (Eager.scanner (catalog ∘ nextCall) D ((slot q).cut t (packCore lengths (fun a => x (key a))))
          (catalog ((slot q).replayRoot os G.shapeBan B))).run (fun a => x (thinType G.shapeBan a.2)) =
        (shapeReplayScanner G B D (shapeRequestTime (physicalTapeExtend os x) t q.val) q.val).run
          (fun o => physicalTapeExtend os x o.2.val) := by
      rw [clockSlotOfRequest_cut_eq lengths key G seed M hMap]
      congr 1
      funext o
      exact (physicalTapeExtend_apply os x (thinType G.shapeBan o.2)).symm
    have hChecks := hx.1.2
    unfold certifiedFiber at hChecks ⊢
    simpa only [hOne] using hChecks
  · exact hPriv


end JSP960.BookJointSurvival.Timeline
