module

public import TrueFourCycleEffectiveHeterogeneousSchur
public import TrueFourCycleEffectiveCoreIntegrals
@[expose] public section

/-! Exact rectangular mass of separated off-core lifetime obligations,
conditional only on the finitely many core marks. A physical lifetime
used twice is measured at the larger deadline. Independent replicas
can be dominated by that common-lifetime envelope without multiplying
survival for the physical clock itself. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

variable {I : Type*} [Fintype I]

theorem separated_lifetime_obligation_mass
    (ν : I → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (left right : I → ℝ) :
    (Measure.pi ν) {x : I → ℝ | ∀ i, left i < x i ∧ right i < x i} =
      ∏ i, ν i (Ioi (max (left i) (right i))) := by
  rw [show {x : I → ℝ | ∀ i, left i < x i ∧ right i < x i} =
      Set.univ.pi (fun i => Ioi (max (left i) (right i))) by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Ioi,max_lt_iff]]
  exact Measure.pi_pi _ _

theorem separated_replica_obligation_dominated
    (ν : I → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (left right : I → ℝ) :
    ((Measure.pi ν).prod (Measure.pi ν))
      {z : (I → ℝ) × (I → ℝ) | (∀ i, left i < z.1 i) ∧ (∀ i, right i < z.2 i)} ≤
      (Measure.pi ν) {x : I → ℝ | ∀ i, left i < x i ∧ right i < x i} := by
  rw [separated_lifetime_obligation_mass]
  rw [show {z : (I → ℝ) × (I → ℝ) |
      (∀ i, left i < z.1 i) ∧ (∀ i, right i < z.2 i)} =
      (Set.univ.pi (fun i => Ioi (left i))) ×ˢ
        (Set.univ.pi (fun i => Ioi (right i))) by
      ext z
      simp only [Set.mem_setOf_eq,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Ioi]]
  rw [Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  have hle (s : ℝ) : ν i (Ioi s) ≤ 1 :=
    (measure_mono (Set.subset_univ (Ioi s))).trans_eq measure_univ
  rcases le_total (left i) (right i) with h|h
  · rw [max_eq_right h]
    simpa only [one_mul] using mul_le_mul' (hle (left i)) (le_refl (ν i (Ioi (right i))))
  · rw [max_eq_left h]
    simpa only [mul_one] using mul_le_mul' (le_refl (ν i (Ioi (left i)))) (hle (right i))

theorem separated_lifetime_upper_benchmark
    (ν : I → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (left right : I → ℝ) (Q : ℝ → ℝ≥0∞)
    (hQ : ∀ i t, ν i (Ioi t) ≤ Q t) :
    (Measure.pi ν) {x : I → ℝ | ∀ i, left i < x i ∧ right i < x i} ≤
      ∏ i, Q (max (left i) (right i)) := by
  rw [separated_lifetime_obligation_mass]
  exact Finset.prod_le_prod' (fun i _ => hQ i _)

end
end JSP960.TrueFourCycle
