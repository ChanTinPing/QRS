module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeWinner
public import Mathlib.MeasureTheory.Constructions.Pi
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
open scoped Classical
noncomputable section

def effectiveTetraPermute (p : Equiv.Perm (Fin 3)) := Equiv.sumCongr p p

theorem effective_tetra_live_role_permute (p : Equiv.Perm (Fin 3))
    (mark : Fin 3→ℝ) (life : TetraPortKey→ℝ) (i : Fin 3) :
    liveGate tetraGreedyResources (mark ∘ p) (life ∘ effectiveTetraPermute p) i ↔
    liveGate tetraGreedyResources mark life (p i) := by
  have hL (m : Fin 3→ℝ) (d : TetraPortKey→ℝ) (j : Fin 3) :
      liveGate tetraGreedyResources m d j ↔
      m j<d (.inl j) ∧ ∀ k : Fin 3,k≠j→m j<d (.inr k) := by
    simp [liveGate,tetraGreedyResources,Finset.forall_mem_insert,Finset.forall_mem_map]
  rw [hL,hL]
  change (_ ∧ (∀ j : Fin 3,j≠i→mark (p i)<life (.inr (p j)))) ↔
    (_ ∧ (∀ j : Fin 3,j≠p i→mark (p i)<life (.inr j)))
  constructor
  · rintro ⟨h₀,h⟩
    refine ⟨h₀,fun j hj=>?_⟩
    obtain ⟨k,rfl⟩ := p.surjective j
    exact h k (fun hki=>hj (congrArg p hki))
  · rintro ⟨h₀,h⟩
    exact ⟨h₀,fun j hj=>h (p j) (fun he=>hj (p.injective he))⟩

theorem effective_tetra_winner_role_permute (p : Equiv.Perm (Fin 3))
    (mark : Fin 3→ℝ) (life : TetraPortKey→ℝ) (i : Fin 3) :
    winsGate tetraGreedyResources (mark ∘ p) (life ∘ effectiveTetraPermute p) i ↔
    winsGate tetraGreedyResources mark life (p i) := by
  simp_rw [winsGate,effective_tetra_live_role_permute]
  constructor
  · rintro ⟨h₀,h⟩
    refine ⟨h₀,fun j hj=>?_⟩
    obtain ⟨k,rfl⟩ := p.surjective j
    exact h k hj
  · rintro ⟨h₀,h⟩
    exact ⟨h₀,fun j=>h (p j)⟩

theorem effective_tetra_life_role_permute_preserving
    (p : Equiv.Perm (Fin 3)) (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun x : TetraPortKey→ℝ=>x ∘ effectiveTetraPermute p)
      (Measure.pi μ) (Measure.pi fun i=>μ (effectiveTetraPermute p i)) := by
  let e := effectiveTetraPermute p
  have h := MeasureTheory.measurePreserving_piCongrLeft μ e
  exact h.symm

#print axioms effective_tetra_winner_role_permute
#print axioms effective_tetra_life_role_permute_preserving
end
end JSP960.TrueFourCycle

