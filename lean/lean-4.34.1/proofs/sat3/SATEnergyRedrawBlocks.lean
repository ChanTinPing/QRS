module

public import SATReverseOwnerCost
@[expose] public section

/-! Product laws commute with reindexing finite blocks of unequal sizes.
The rectangles are pulled back to genuine rectangles, including empty
blocks. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport
variable {I J A : Type} [Fintype I] [Fintype J] [MeasurableSpace A]
    {n : I → ℕ} (a : (Σ i : I, Fin (n i)) ≃ J)

def flattenBlocks (x : (i : I) → Fin (n i) → A) (j : J) : A :=
  x (a.symm j).1 (a.symm j).2

omit [Fintype I] [Fintype J] [MeasurableSpace A] in
theorem flatten_apply (x : (i : I) → Fin (n i) → A) (i : I) (k : Fin (n i)) :
    flattenBlocks a x (a ⟨i,k⟩) = x i k := by
  exact congrArg (fun p : Σ j : I, Fin (n j) => x p.1 p.2) (a.symm_apply_apply ⟨i,k⟩)

omit [Fintype I] [Fintype J] in
theorem flatten_meas :
    Measurable (flattenBlocks a : ((i:I) → Fin (n i) → A) → J → A) :=
  Measurable.of_eval fun j =>
    (measurable_pi_apply (a.symm j).2).comp (show Measurable (fun x : (i:I) → Fin (n i) → A => x (a.symm j).1) from measurable_pi_apply _)

variable (μ : J → Measure A) [∀ j, IsProbabilityMeasure (μ j)]

def blockLaw (i : I) : Measure (Fin (n i) → A) :=
  Measure.pi (fun k => μ (a ⟨i,k⟩))

omit [Fintype I] [Fintype J] in
instance block_probability (i : I) : IsProbabilityMeasure (blockLaw a μ i) := by
  unfold blockLaw
  infer_instance

theorem flatten_map :
    (Measure.pi (blockLaw a μ)).map (flattenBlocks a) = Measure.pi μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hpre : (flattenBlocks a) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => Set.pi Set.univ (fun k => s (a ⟨i,k⟩))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h i k
      simpa only [flatten_apply] using h (a ⟨i,k⟩)
    · intro h j
      obtain ⟨⟨i,k⟩,rfl⟩ := a.surjective j
      rw [flatten_apply]
      exact h i k
  rw [Measure.map_apply (flatten_meas a)
    (MeasurableSet.univ_pi hs),hpre,Measure.pi_pi]
  rw [← Equiv.prod_comp a (fun j => μ j (s j)),Fintype.prod_sigma]
  exact prod_congr rfl fun _ _ => Measure.pi_pi _ _

theorem flatten_integral {f : (J → A) → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ x, f (flattenBlocks a x) ∂Measure.pi (blockLaw a μ) := by
  rw [← flatten_map a μ, integral_map (flatten_meas a).aemeasurable hf.aestronglyMeasurable]

#print axioms flatten_integral
end Response.SATModel.ReverseReport
