module

public import BookPrivateCavitySameMStaticTrueDegreeGateBranchMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_subtape_preserving {A B : Type*} [Fintype A] [Fintype B]
    (g : A → B) (hg : Function.Injective g) (μ : B → Measure ℝ)
    [∀ j,IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun (x : B → ℝ) (i : A) => x (g i))
      (Measure.pi μ) (Measure.pi fun i=>μ (g i)) := by
  let F (x : B → ℝ) (i : A) := x (g i)
  have hF : Measurable F := measurable_pi_lambda _ (fun i=>measurable_pi_apply (g i))
  refine ⟨hF,?_⟩
  apply (Measure.pi_eq (fun s hs=>?_)).symm
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs)]
  let S := Function.extend g s (fun _=>Set.univ)
  have hS (i : A) : S (g i) = s i := hg.extend_apply _ _ _
  have hOut (j : B) (hj : j∉Finset.univ.image g) : S j=Set.univ := by
    unfold S
    apply Function.extend_apply'
    simpa only [Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hj
  have hSet : F ⁻¹' Set.univ.pi s = Set.univ.pi S := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    change (∀ i,x (g i)∈s i) ↔ ∀ j,x j∈S j
    constructor
    · intro h j
      by_cases hj : j ∈ Finset.univ.image g
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
        rw [hS]
        exact h i
      · rw [hOut j hj]
        exact Set.mem_univ _
    · intro h i
      specialize h (g i)
      rwa [hS] at h
  rw [hSet,Measure.pi_pi,←Finset.prod_subset (Finset.subset_univ (Finset.univ.image g))
    (fun j _ hj=>by rw [hOut j hj,measure_univ]),
    Finset.prod_image (fun _ _ _ _ hab=>hg hab)]
  simp only [hS]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
