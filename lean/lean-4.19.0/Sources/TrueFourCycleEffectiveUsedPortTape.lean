module

public import TrueFourCycleEffectiveNamedPortTape
public import TrueFourCycleEffectiveHeterogeneousMarginal
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

/-- Used named offers and used physical resources may be strict subsets
of the master clock roster. The injection is the only geometry input.
In particular, distinct effective paths need not have identical
off-lifetime laws at different resources. -/
theorem effective_used_named_and_port_lifetimes_preserve
    {N P A M R : Type*} [Fintype N] [Fintype P] [Fintype A] [Fintype M] [Fintype R]
    (μ : N ⊕ (P×A)→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (eN : M↪N) (eP : R↪P)
    (death : P→(A→ℝ)→ℝ) (hD : ∀ p,Measurable (death p)) :
    MeasurePreserving
      (fun x=>(fun m=>x (.inl (eN m)),
        fun r=>death (eP r) (fun a=>x (.inr (eP r,a)))))
      (Measure.pi μ)
      ((Measure.pi fun m=>μ (.inl (eN m))).prod
        (Measure.pi fun r=>Measure.map (death (eP r)) (Measure.pi fun a=>μ (.inr (eP r,a))))) := by
  let portLaw (p : P) := Measure.map (death p) (Measure.pi fun a : A=>μ (.inr (p,a)))
  letI (p : P) : IsProbabilityMeasure (portLaw p) := isProbabilityMeasure_map (hD p).aemeasurable
  have h := effective_named_and_port_lifetimes_preserve μ death hD
  have hm := effective_heterogeneous_clock_marginal (fun n=>μ (.inl n)) eN
  have hr := effective_heterogeneous_clock_marginal portLaw eP
  exact (hm.prod hr).comp h

#print axioms effective_used_named_and_port_lifetimes_preserve
end
end JSP960.TrueFourCycle
