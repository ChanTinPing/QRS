module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerLiteral
public import TrueFourCycleNativeTetraGreedyTape
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
open scoped Classical BigOperators
noncomputable section

def effectiveTetraForgetOwnSeed (life : TetraPortKey→ℝ) : EffectiveTetraOtherLives :=
  ((life (.inr 1),life (.inr 2)),life (.inl 1),life (.inl 2),life (.inr 0))

/-- The physical packed gate use the same ordered exterior coordinates as
the winner integral, with the focal ordered seed coordinate removed only
because its life exceeds the focal mark. No inter-rival independence. -/
theorem effective_tetra_native_winner_zero_iff
    (mark : Fin 3→ℝ) (life : TetraPortKey→ℝ) (h : mark 0 < life (.inl 0)) :
    winsGate tetraGreedyResources mark life 0 ↔
      effectiveTetraForgetOwnSeed life ∈ effectiveTetraLiteralWinner (mark 0) (mark 1) (mark 2) := by
  have hL (i : Fin 3) : liveGate tetraGreedyResources mark life i ↔
      mark i<life (.inl i) ∧ ∀ j : Fin 3,j≠i→mark i<life (.inr j) := by
    simp [liveGate,tetraGreedyResources,Finset.forall_mem_insert,Finset.forall_mem_map]
  have h0 : liveGate tetraGreedyResources mark life 0 ↔
      mark 0<life (.inr 1) ∧ mark 0<life (.inr 2) := by
    rw [hL]
    constructor
    · exact fun H=>⟨H.2 1 (by decide),H.2 2 (by decide)⟩
    · intro H
      refine ⟨h,fun j hj=>?_⟩
      fin_cases j <;> simp_all
  have h1 : liveGate tetraGreedyResources mark life 1 ↔
      mark 1<life (.inl 1) ∧ mark 1<life (.inr 0) ∧ mark 1<life (.inr 2) := by
    rw [hL]
    constructor
    · exact fun H=>⟨H.1,H.2 0 (by decide),H.2 2 (by decide)⟩
    · rintro ⟨H₀,H₁,H₂⟩
      refine ⟨H₀,fun j hj=>?_⟩
      fin_cases j <;> simp_all
  have h2 : liveGate tetraGreedyResources mark life 2 ↔
      mark 2<life (.inl 2) ∧ mark 2<life (.inr 0) ∧ mark 2<life (.inr 1) := by
    rw [hL]
    constructor
    · exact fun H=>⟨H.1,H.2 0 (by decide),H.2 1 (by decide)⟩
    · rintro ⟨H₀,H₁,H₂⟩
      refine ⟨H₀,fun j hj=>?_⟩
      fin_cases j <;> simp_all
  unfold winsGate effectiveTetraLiteralWinner effectiveTetraForgetOwnSeed
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨H,HL⟩
    obtain ⟨Ha,Hb⟩ := h0.mp H
    refine ⟨Ha,Hb,?_,?_⟩
    · rintro ⟨H01,H1,H3,H5⟩
      exact (not_lt_of_ge (HL 1 (h1.mpr ⟨H1,H3,H5⟩))) H01
    · rintro ⟨H02,H2,H4,H6⟩
      exact (not_lt_of_ge (HL 2 (h2.mpr ⟨H2,H4,H6⟩))) H02
  · rintro ⟨Ha,Hb,H1,H2⟩
    refine ⟨h0.mpr ⟨Ha,Hb⟩,fun j=>?_⟩
    fin_cases j
    · exact fun _=>le_rfl
    · intro H
      apply le_of_not_gt
      intro H01
      exact H1 ⟨H01,(h1.mp H).1,(h1.mp H).2.1,(h1.mp H).2.2⟩
    · intro H
      apply le_of_not_gt
      intro H02
      exact H2 ⟨H02,(h2.mp H).1,(h2.mp H).2.1,(h2.mp H).2.2⟩

#print axioms effective_tetra_native_winner_zero_iff
end
end JSP960.TrueFourCycle

