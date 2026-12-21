module

public import BookJointSurvivalCertificateMeasurable
@[expose] public section

/-! The fixed-shape upper bound applies directly to the coordinates of
the physical clock law. Logical private clocks are only independent
auxiliary factors, not independent replacements for the true graph. -/

namespace JSP960.BookJointSurvival
open JSP960.BookSingleSurvival
open FirstRead MeasureTheory Set
open scoped BigOperators ENNReal

def packCore {N : ℕ} (lengths : Fin N → ℕ)
    (x : (Σ j, Fin (lengths j)) → ℝ) : CoreTimeArray lengths := fun j i => x ⟨j,i⟩

theorem packCore_preserving {N : ℕ} (lengths : Fin N → ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (packCore lengths) (PriorityClockLaw.clockMeasure μ) (coreTimeMeasure μ lengths) := by
  classical
  have hM : Measurable (packCore lengths) := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (⟨j,i⟩ : Σ j, Fin (lengths j))
  refine ⟨hM,?_⟩
  symm
  unfold coreTimeMeasure
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply hM (MeasurableSet.univ_pi hA)]
  have hE : packCore lengths ⁻¹' (Set.univ.pi A) =
      {x : (Σ j, Fin (lengths j)) → ℝ | ∀ j, (fun c => x ⟨j,c⟩) ∈ A j} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_ofPred_eq]
    rfl
  rw [hE]
  exact block_probability_product μ (fun j => Fin (lengths j)) A hA

variable {I J : Type*} [Fintype I] [Fintype J]
variable {Addr : J → Type*} [∀ j, Fintype (Addr j)]

noncomputable def physicalReplay {N : ℕ} (lengths : Fin N → ℕ) (key : (Σ j, Fin (lengths j)) ↪ I)
    (x : I → ℝ) : CoreTimeArray lengths × (freeIndices key → ℝ) :=
  (packCore lengths (splitClocks key x).1,(splitClocks key x).2)

theorem physicalReplay_preserving {N : ℕ} (lengths : Fin N → ℕ) (key : (Σ j, Fin (lengths j)) ↪ I)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (physicalReplay lengths key) (PriorityClockLaw.clockMeasure μ)
      ((coreTimeMeasure μ lengths).prod (PriorityClockLaw.clockMeasure μ)) := by
  let ν : Measure (freeIndices key → ℝ) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν := by
    unfold ν PriorityClockLaw.clockMeasure
    infer_instance
  let ξ : Measure ((Σ j, Fin (lengths j)) → ℝ) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ξ := by
    unfold ξ PriorityClockLaw.clockMeasure
    infer_instance
  have hPack : MeasurePreserving (packCore lengths) ξ (coreTimeMeasure μ lengths) :=
    packCore_preserving lengths μ
  exact (hPack.prod (MeasurePreserving.id ν)).comp
    (split_independent_core_clocks μ key)

/-- The clock upper bound for one fixed, entirely specified positive
certificate in the original host clock measure. Off-core read types
are typed by the complement of the selected core. -/
theorem physical_fixed_certificate_upper
    [DecidableEq (Σ j, Addr j)] {N : ℕ} (lengths : Fin N → ℕ)
    (key : (Σ j, Fin (lengths j)) ↪ I)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (children : (j : J) → Addr j → List (Addr j))
    (roots : (j : J) → List (Addr j)) (depth : J → ℕ)
    (cut : J → CoreTimeArray lengths → ℝ) (hCut : ∀ j, Measurable (cut j))
    (kind : (Σ j, Addr j) → freeIndices key)
    (cert : Set (I → ℝ))
    (hNec : ∀ x ∈ cert,
      let y := physicalReplay lengths key x
      (∀ j, StrictMono (y.1 j)) ∧ certifiedFiber
        (fun j (z : CoreTimeArray lengths × (freeIndices key → ℝ)) =>
          (Eager.scanner (children j) (depth j) (cut j z.1) (roots j)).run
            (fun a => z.2 (kind ⟨j,a⟩))) kind y)
    (β : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hPos : (∫⁻ t, w t ∂μ) ≠ 0) (hFin : (∫⁻ t, w t ∂μ) < ⊤)
    (hPriv : ∀ u, (∀ j, StrictMono (u j)) →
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
  let F : Set (Y × (K → ℝ)) := {z | (∀ j, StrictMono (z.1 j)) ∧
    certifiedFiber (fun j (u : Y × (K → ℝ)) =>
      (P u.1 j).run (fun a => u.2 (kind ⟨j,a⟩))) kind z}
  have hF : MeasurableSet F :=
    replay_certificate_measurable lengths kind children roots depth cut hCut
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
      apply fixed_chain_certificate_mass lengths μ P Finset.univ.toList (by simp) kind
        (η ⁻¹' F) (hF.preimage hη.measurable)
      · intro u j
        exact scanner_measurable (fun (x : Tape (Σ j, Addr j) K ℝ) a => x (.inr (kind ⟨j,a⟩)))
          (fun a => measurable_pi_apply (Sum.inr (kind ⟨j,a⟩) : (Σ j, Addr j) ⊕ K))
          (children j) (depth j) (fun _ => cut j u) measurable_const (roots j)
      · intro u j
        exact scanner_measurable (fun x : Addr j → ℝ => x) (fun a => measurable_pi_apply a)
          (children j) (depth j) (fun _ => cut j u) measurable_const (roots j)
      · intro z hz
        exact hz.2.1
      · intro z hz
        exact hz.2.2
      · exact hw
      · exact hPos
      · exact hFin
      · intro z hz
        exact hz.1
      · exact hPriv

end JSP960.BookJointSurvival
