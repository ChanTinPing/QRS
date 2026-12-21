module

public import TerminalDegreeGridEventTransfer
@[expose] public section

/-! Exact transfer of any comparison-invariant cutoff event between
the continuous fresh tape and a finite grid. Ties are charged once;
they are not conditioned away from subsequent adaptive histories. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory CriticalQuery CriticalQuery.Predictable
open JSP960.PriorityClockLaw
open scoped ENNReal
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem degree_clock_cylinder_measure_eq_ranks
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (A : (E→ℝ)→Prop) (B : GridRank E→Prop) [DecidablePred B]
    (good : (E→ℝ)→Prop)
    (hGood : ∀ᵐ x ∂(clockMeasure μ),good x)
    (hC : ∀ x e,x∈chamber e→good x→(A x↔B e)) :
    (clockMeasure μ {x | A x}).toReal=probability (uniformFinite (GridRank E)) B := by
  classical
  let S := (univ : Finset (GridRank E)).filter B
  have hEq : ({x | A x} : Set (E→ℝ)) =ᵐ[clockMeasure μ] rankingEvent S := by
    filter_upwards [ae_injective (I:=E) μ,hGood] with x hI hX
    obtain ⟨e,he⟩:=exists_chamber hI
    apply propext
    change A x↔x∈rankingEvent S
    constructor
    · intro hx
      have hB := (hC x e he hX).mp hx
      exact Set.mem_iUnion.mpr ⟨⟨e,mem_filter.mpr ⟨mem_univ _,hB⟩⟩,he⟩
    · intro hx
      obtain ⟨f,hf⟩:=Set.mem_iUnion.mp hx
      exact (hC x f.val hf hX).mpr (mem_filter.mp f.2).2
  rw [measure_congr hEq]
  exact (uniform_rank_probability_eq_clock_chambers μ B).symm

theorem degree_clock_grid_to_continuous_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (m : ℕ)
    (U : (E→Fin (m+1))→Prop) (A : (E→ℝ)→Prop) (B : GridRank E→Prop) [DecidablePred B]
    (good : (E→ℝ)→Prop) (hGood : ∀ᵐ x ∂(clockMeasure μ),good x)
    (hC : ∀ x e,x∈chamber e→good x→(A x↔B e))
    (hD : ∀ x e,gridChamber e x→(U x↔B e)) :
    |probability (gridLaw m) U-(clockMeasure μ {x | A x}).toReal|≤
      (Fintype.card E:ℝ)^2/(m+1:ℝ) := by
  rw [degree_clock_cylinder_measure_eq_ranks μ A B good hGood hC]
  exact grid_event_to_uniform_rank m U B hD

#print axioms degree_clock_grid_to_continuous_event
end
end JSP960.TerminalDegreeAdaptive
