module

public import TrueFourCycleEffectiveLifetimeEnvelope
@[expose] public section

/-! In the effective disabled-seed tetrahedron, each off-core
spoke is incident to exactly two enabled faces. Its two deadlines
are imposed on one scalar lifetime, never independent copies.
The three observed root survivals factor independently of these
spoke requirements under the declared separated model. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

def tetraOutsideDeadlineL (s : Fin 3 → ℝ) : Fin 3 → ℝ := ![s 1,s 0,s 0]
def tetraOutsideDeadlineR (s : Fin 3 → ℝ) : Fin 3 → ℝ := ![s 2,s 2,s 1]

theorem effective_tetra_eligible_lifetime_mass
    (ν ρ : Fin 3 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (s t : Fin 3 → ℝ) :
    ((Measure.pi ρ).prod (Measure.pi ν))
      {z : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        (∀ i, t i < z.1 i) ∧
        (∀ i, tetraOutsideDeadlineL s i < z.2 i ∧ tetraOutsideDeadlineR s i < z.2 i)} =
    (∏ i,ρ i (Ioi (t i))) *
        (ν 0 (Ioi (max (s 1) (s 2))) *
         ν 1 (Ioi (max (s 0) (s 2))) *
         ν 2 (Ioi (max (s 0) (s 1)))) := by
  rw [show {z : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        (∀ i, t i < z.1 i) ∧
        (∀ i, tetraOutsideDeadlineL s i < z.2 i ∧ tetraOutsideDeadlineR s i < z.2 i)} =
      (Set.univ.pi (fun i => Ioi (t i))) ×ˢ
        {x | ∀ i, tetraOutsideDeadlineL s i < x i ∧ tetraOutsideDeadlineR s i < x i} by
        ext z
        simp only [Set.mem_ofPred_eq,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Ioi]]
  rw [Measure.prod_prod,Measure.pi_pi,separated_lifetime_obligation_mass,Fin.prod_univ_three]
  simp [Fin.prod_univ_three,tetraOutsideDeadlineL,tetraOutsideDeadlineR]

theorem effective_tetra_spoke_mass_ordered (ν : Fin 3 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    (s : Fin 3 → ℝ) (h01 : s 0 ≤ s 1) (h12 : s 1 ≤ s 2) :
    Measure.pi ν {z : Fin 3 → ℝ | ∀ i,
      tetraOutsideDeadlineL s i < z i ∧ tetraOutsideDeadlineR s i < z i} =
      ν 0 (Ioi (s 2))*ν 1 (Ioi (s 2))*ν 2 (Ioi (s 1)) := by
  rw [separated_lifetime_obligation_mass,Fin.prod_univ_three]
  simp [tetraOutsideDeadlineL,tetraOutsideDeadlineR,max_eq_right h01,max_eq_right h12,
    max_eq_right (h01.trans h12)]

end
end JSP960.TrueFourCycle
