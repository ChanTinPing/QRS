module

public import BookJointSurvivalPaidCoordinates
public import BookJointSurvivalTimedIntegral
@[expose] public section

/-! The exact fixed-certificate product is integrated in the actual
independent selected clock coordinates. Warm-site weights are charged
under the original product law, not the law of a conforming trace. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival
open Timeline FirstRead MeasureTheory
open scoped BigOperators ENNReal

noncomputable def BirthLog.increasingPhysicalCoordinate {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (ty : Fin m → Offer) (a : L.clockCoord M ty) : Offer :=
  L.physicalCoordinate M ty ⟨a.1,a.2.rev⟩

theorem BirthLog.increasing_coordinate_inj {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (ty : Fin m → Offer) (hT : ∀ i, faceVerts (ty i) = L.birthVertices i) :
    Function.Injective (L.increasingPhysicalCoordinate M ty) := by
  intro a b h
  have hE := L.physicalCoordinate_injective M ty hT h
  have hRev := congrArg (fun x : L.clockCoord M ty => (⟨x.1,x.2.rev⟩ : L.clockCoord M ty)) hE
  cases a
  cases b
  simpa using hRev

theorem BirthLog.increasing_coordinate_range {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (ty : Fin m → Offer) :
    Set.range (L.increasingPhysicalCoordinate M ty) = ↑(L.retainedBirthTypes M ty) := by
  rw [← L.physicalCoordinate_range]
  ext t
  constructor
  · rintro ⟨a,h⟩
    exact ⟨⟨a.1,a.2.rev⟩,h⟩
  · rintro ⟨a,h⟩
    exact ⟨⟨a.1,a.2.rev⟩,by simpa [BirthLog.increasingPhysicalCoordinate] using h⟩

theorem BirthLog.increasing_time_chamber {m : ℕ} {V : Type*} [LinearOrder V]
    (L : BirthLog m) (M : Finset Edge) (ty : Fin m → Offer)
    (prio : Offer → V) (r : L.chainRootType M)
    (h : StrictAnti (fun i : Fin (L.clockChains M ty r.val).length =>
      prio (L.physicalCoordinate M ty ⟨r,i⟩))) :
    StrictMono (fun i : Fin (L.clockChains M ty r.val).length =>
      prio (L.increasingPhysicalCoordinate M ty ⟨r,i⟩)) := by
  intro i j hij
  exact h (Fin.rev_lt_rev.mpr hij)

abbrev CoreTimeArray {N : ℕ} (lengths : Fin N → ℕ) :=
  (j : Fin N) → Fin (lengths j) → ℝ

noncomputable def coreTimeMeasure {N : ℕ} (μ : Measure ℝ) (lengths : Fin N → ℕ) :
    Measure (CoreTimeArray lengths) :=
  Measure.pi fun j => Measure.pi fun _ : Fin (lengths j) => μ

/-- Positive-extra per-certificate upper, directly wired to the genuine
common-to-private first-read product. The hypotheses isolate shape
coverage (elsewhere) and the local private calibration (not an ER
replacement for the true process). -/
theorem fixed_chain_certificate_mass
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
    (hOrder : ∀ z ∈ F, ∀ j, StrictMono (z.1 j))
    (hPriv : ∀ u, (∀ j, StrictMono (u j)) →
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
    exact (fixed_assay_certificate_clock_bound μ (program u) checks hAll kind
      (Prod.mk u ⁻¹' F) (hT u) (hP u) (fun x hx => hTrue _ hx)
      (fun x hx => hWords _ hx)).trans (hPriv u hU)

end JSP960.BookJointSurvival
