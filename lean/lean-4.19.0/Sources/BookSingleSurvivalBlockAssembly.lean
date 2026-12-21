module

public import BookSingleSurvivalObservable
public import BookSingleSurvivalContinuousConditioning
@[expose] public section

/-!
# Joining continuous coupling and first-level block conditioning

Regrouping IID occurrence addresses into their first-level owners gives
exactly a product of the block laws, with no hidden dependence between
blocks. Actual shared priorities are the other lane of the coupling.
This file joins the genuine shared-clock lower bound and the rare-event
conditioning budget. The caller supplies the graph-geometric local
witness cover and its quantitative mass; those are not silently replaced
by the whole ideal-positive probability.
-/

namespace JSP960.BookSingleSurvival.BlockAssembly

open MeasureTheory Set Eager Observable ContinuousConditioning
open scoped BigOperators ENNReal

noncomputable section

universe u v w t

variable {O : Type u} {I : Type v} {K : Type w}

abbrev BlockTape (owner : O → I) (i : I) :=
  {o // owner o = i} → ℝ

/-- Forget the explicit grouping of clocks by first-level candidate. -/
def flatten (owner : O → I) (x : ∀ i, BlockTape owner i) : O → ℝ :=
  fun o => x (owner o) ⟨o, rfl⟩

theorem flatten_coord_measurable (owner : O → I) (o : O) :
    Measurable (fun x : (∀ i, BlockTape owner i) => flatten owner x o) :=
  (measurable_pi_apply (⟨o, rfl⟩ : {p // owner p = owner o})).comp
    (measurable_pi_apply (owner o))

variable [Fintype O] [Fintype I] [DecidableEq I]

/-- IID clock weights factor exactly over the disjoint address
fibers. This is measure equality, valid also for nonatomic clocks. -/
theorem flatten_preserves (μ : Measure ℝ) [SigmaFinite μ] (owner : O → I) :
    MeasurePreserving (flatten owner)
      (Measure.pi (fun i => Measure.pi (fun _ : {o // owner o = i} => μ)))
      (Measure.pi (fun _ : O => μ)) := by
  classical
  have hmeas : Measurable (flatten owner) := measurable_pi_iff.mpr (flatten_coord_measurable owner)
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.pi Set.countable_univ (fun o _ => hs o))]
  have hset : flatten owner ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun o : {o // owner o = i} => s o)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, flatten]
    constructor
    · intro h i o
      rcases o with ⟨o, he⟩
      subst i
      exact h o
    · intro h o
      exact h (owner o) ⟨o, rfl⟩
  rw [hset, Measure.pi_pi]
  simp only [Measure.pi_pi]
  let f : (Σ i : I, {o // owner o = i}) → ℝ≥0∞ := fun b => μ (s b.2)
  change (∏ i : I, ∏ o : {o // owner o = i}, f ⟨i, o⟩) = ∏ o, μ (s o)
  rw [← Fintype.prod_sigma f]
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv owner) _ _ (fun _ => rfl)

private theorem combined_left_event [Fintype K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Set (O → ℝ)) (hA : MeasurableSet A) :
    (Measure.pi (fun _ : O ⊕ K => μ)) {x : Tape O K ℝ | (fun o => x (.inl o)) ∈ A} =
      (Measure.pi (fun _ : O => μ)) A := by
  have h := measurePreserving_sumPiEquivProdPi (fun _ : O ⊕ K => μ)
  have he : {x : Tape O K ℝ | (fun o => x (.inl o)) ∈ A} =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : O ⊕ K => ℝ)) ⁻¹' (A ×ˢ univ) := by
    ext x
    simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  rw [he, h.measure_preimage (hA.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, measure_univ, mul_one]

private theorem combined_right_event [Fintype K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Set (K → ℝ)) (hA : MeasurableSet A) :
    (Measure.pi (fun _ : O ⊕ K => μ)) {x : Tape O K ℝ | (fun k => x (.inr k)) ∈ A} =
      (Measure.pi (fun _ : K => μ)) A := by
  have h := measurePreserving_sumPiEquivProdPi (fun _ : O ⊕ K => μ)
  have he : {x : Tape O K ℝ | (fun k => x (.inr k)) ∈ A} =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : O ⊕ K => ℝ)) ⁻¹' (univ ×ˢ A) := by
    ext x
    simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  rw [he, h.measure_preimage (MeasurableSet.univ.prod hA).nullMeasurableSet,
    Measure.prod_prod, measure_univ, one_mul]

variable [Fintype K] [DecidableEq O] [DecidableEq K]

/-- The shared-clock law dominates conflict-free ideal positivity with
exactly the block product measures used in conditioning. -/
theorem grouped_eager_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (owner : O → I) (kind : O → K) (children : O → List O)
    (fuel : Nat) (roots : List (ℝ × List O)) :
    (Measure.pi (fun i => Measure.pi (fun _ : {o // owner o = i} => μ)))
        {x : (∀ i, BlockTape owner i) |
          ((book children fuel roots).run (flatten owner x)).2 = true ∧
            NoConflict kind ((book children fuel roots).run (flatten owner x)).1} ≤
      (Measure.pi (fun _ : K => μ))
        {x : K → ℝ | ((book children fuel roots).run (fun o => x (kind o))).2 = true} := by
  let A : Set (O → ℝ) := {x |
    ((book children fuel roots).run x).2 = true ∧
      NoConflict kind ((book children fuel roots).run x).1}
  let B : Set (K → ℝ) := {x | ((book children fuel roots).run (fun o => x (kind o))).2 = true}
  have hA : MeasurableSet A :=
    book_run_event_measurable children fuel roots (fun x => x)
      (fun o => measurable_pi_apply o) (fun r => r.2 = true ∧ NoConflict kind r.1)
  have hB : MeasurableSet B :=
    book_run_event_measurable children fuel roots (fun (x : K → ℝ) o => x (kind o))
      (fun o => measurable_pi_apply (kind o)) (fun r => r.2 = true)
  change (Measure.pi (fun i => Measure.pi (fun _ : {o // owner o = i} => μ)))
    (flatten owner ⁻¹' A) ≤ (Measure.pi (fun _ : K => μ)) B
  rw [(flatten_preserves μ owner).measure_preimage hA.nullMeasurableSet]
  rw [← combined_left_event (K := K) μ A hA, ← combined_right_event (O := O) μ B hB]
  exact continuous_eager_book_lower μ kind children fuel roots

/-- The finite-handoff lower bound for the continuous shared-clock book.
The locality input identifies ideal positivity with candidate failures.
The sole rare-event loss is the sum of the unconditional masses of
two-block witnesses, divided by b². -/
theorem book_lower_of_block_witnesses {J : Type t}
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (owner : O → I) (kind : O → K) (children : O → List O)
    (fuel : Nat) (roots : List (ℝ × List O))
    (Kblock : ∀ i, Set (BlockTape owner i))
    (hK : ∀ i, MeasurableSet (Kblock i))
    (hpos : ∀ i, (Measure.pi (fun _ : {o // owner o = i} => μ)) (Kblock i) ≠ 0)
    (hlocal : ∀ x : ∀ i, BlockTape owner i,
      ((book children fuel roots).run (flatten owner x)).2 = true ↔ x ∈ allKeep Kblock)
    (js : Finset J) (W : J → PairWitness (X := BlockTape owner))
    (hs : ∀ j ∈ js, (W j).support.card ≤ 2) (b : ℝ≥0∞) (hb : b ≤ 1)
    (hkeep : ∀ j ∈ js, ∀ i ∈ (W j).support,
      b ≤ (Measure.pi (fun _ : {o // owner o = i} => μ)) (Kblock i))
    (hcover : ∀ x, x ∈ allKeep Kblock →
      ¬NoConflict kind ((book children fuel roots).run (flatten owner x)).1 →
        ∃ j ∈ js, x ∈ (W j).event) :
    (Measure.pi (fun i => Measure.pi (fun _ : {o // owner o = i} => μ))) (allKeep Kblock) *
      (1 - ∑ j ∈ js, (Measure.pi (fun i => Measure.pi
        (fun _ : {o // owner o = i} => μ))) (W j).event / b ^ 2) ≤
    (Measure.pi (fun _ : K => μ))
      {x : K → ℝ | ((book children fuel roots).run (fun o => x (kind o))).2 = true} := by
  let ν := fun i => Measure.pi (fun _ : {o // owner o = i} => μ)
  let bad : Set (∀ i, BlockTape owner i) :=
    {x | ¬NoConflict kind ((book children fuel roots).run (flatten owner x)).1}
  have hbad : MeasurableSet bad :=
    book_run_event_measurable children fuel roots (flatten owner)
      (flatten_coord_measurable owner) (fun r => ¬NoConflict kind r.1)
  have hcov : bad ∩ allKeep Kblock ⊆ ⋃ j ∈ js, (W j).event := by
    intro x hx
    obtain ⟨j, hj, h⟩ := hcover x hx.2 hx.1
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, h⟩⟩
  have he := conditional_conflict_le_pair_sum ν Kblock hpos js bad W hbad hs b hb hkeep hcov
  apply (good_mass_ge_relative ν Kblock hpos hK bad hbad _ he).trans
  have hset : allKeep Kblock \ bad =
      {x | ((book children fuel roots).run (flatten owner x)).2 = true ∧
        NoConflict kind ((book children fuel roots).run (flatten owner x)).1} := by
    ext x
    simp [bad, ← hlocal x]
  rw [hset]
  exact grouped_eager_lower μ owner kind children fuel roots

end

end JSP960.BookSingleSurvival.BlockAssembly
