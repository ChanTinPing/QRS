module

public import TrueFourCycleEffectiveProbeOrderTail
public import TrueFourCycleEffectiveDisjointMarks
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset
open scoped Classical BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 7000000 in
/-- Exactly two disjoint ordered prefixes of the same product
bank. The reverse prefix is shortened to L-k so it does not reuse
the single central clock in the k+l=L+1 joint sector. -/
theorem effective_proxy_disjoint_orders_probability
    {L k : ℕ} (hk : k≤L) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (t s : ℝ) :
    let μ := PriorityClockLaw.clockMeasure (I:=Fin L) ν
    let A := {m : Fin L→ℝ | EffectiveOrderedMarkPrefix m k t}
    let B := {m : Fin L→ℝ | EffectiveOrderedMarkPrefix (fun j=>m j.rev) (L-k) s}
    μ (A∩B)≤(k.factorial:ℝ≥0∞)⁻¹*((L-k).factorial:ℝ≥0∞)⁻¹ := by
  classical
  intro μ A B
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let f := A.indicator (fun _=>(1:ℝ))
  let g := B.indicator (fun _=>(1:ℝ))
  have hA : MeasurableSet A := effective_ordered_prefix_measurable k t
  have hB : MeasurableSet B := effective_ordered_reflected_prefix_measurable (L-k) s
  have hf : ∀ x y : Fin L→ℝ, (∀ i,i.val<k→x i=y i)→f x=f y := by
    intro x y hxy
    unfold f
    have h : x∈A ↔ y∈A := effective_mark_order_congr t hxy
    by_cases ha : x∈A
    · simp only [indicator_of_mem ha,indicator_of_mem (h.1 ha)]
    · simp only [indicator_of_notMem ha,indicator_of_notMem (fun hy=>ha (h.2 hy))]
  have hg : ∀ x y : Fin L→ℝ, (∀ i,¬i.val<k→x i=y i)→ g x=g y := by
    intro x y hxy
    unfold g
    have hr (i : Fin L) (hi : i.val<L-k) : x i.rev=y i.rev := by
      apply hxy
      rw [Fin.val_rev]
      have h := i.isLt
      omega
    have h : x∈B ↔ y∈B := effective_mark_order_congr s hr
    by_cases hb : x∈B
    · simp only [indicator_of_mem hb,indicator_of_mem (h.1 hb)]
    · simp only [indicator_of_notMem hb,indicator_of_notMem (fun hy=>hb (h.2 hy))]
  have hJoint := effective_integral_mark_functions_from_disjoint_readsets
    (fun _=>ν) (fun i : Fin L=>i.val<k) f g hf hg
  have he : (fun m=>f m*g m)=(A∩B).indicator (fun _=>(1:ℝ)) := by
    funext m
    by_cases ha : m∈A <;> by_cases hb : m∈B <;> simp [f,g,ha,hb]
  rw [he] at hJoint
  unfold f g at hJoint
  simp only [integral_indicator hA,integral_indicator hB,integral_indicator (hA.inter hB),
    integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] at hJoint
  have hEq : (μ (A∩B)).toReal=(μ A).toReal*(μ B).toReal := hJoint
  have hExact : μ (A∩B)=μ A*μ B := by
    have h₁ := measure_ne_top μ (A∩B)
    have h₂ := ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B)
    apply le_antisymm
    · apply (ENNReal.toReal_le_toReal h₁ h₂).mp
      rw [ENNReal.toReal_mul,hEq]
    · apply (ENNReal.toReal_le_toReal h₂ h₁).mp
      rw [ENNReal.toReal_mul,hEq]
  rw [hExact]
  exact mul_le_mul' (effective_named_prefix_factorial_bound hk ν t)
    (effective_reflected_named_prefix_factorial_bound (Nat.sub_le _ _) ν s)

#print axioms effective_proxy_disjoint_orders_probability
end
end JSP960.TrueFourCycle
