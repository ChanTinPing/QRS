module

public import TrueFourCycleEffectiveUsedPortTape
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

/-- A distinct passive root is one extra physical resource, not a
second sample of any active core port. The resulting closed tape
has exactly a product with that one measured death law. -/
theorem effective_used_named_active_and_passive_deaths_preserve
    {N P A M R : Type*} [Fintype N] [Fintype P] [Fintype A] [Fintype M] [Fintype R]
    (μ : N ⊕ (P×A)→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (eN : M↪N) (eP : R↪P) (passive : P) (hSep : ∀ r,eP r≠passive)
    (death : P→(A→ℝ)→ℝ) (hD : ∀ p,Measurable (death p)) :
    MeasurePreserving
      (fun x=>((fun m=>x (.inl (eN m)),fun r=>death (eP r) (fun a=>x (.inr (eP r,a)))),
        death passive (fun a=> x (.inr (passive,a)))))
      (Measure.pi μ)
      (((Measure.pi fun m=>μ (.inl (eN m))).prod
        (Measure.pi fun r=>Measure.map (death (eP r)) (Measure.pi fun a=>μ (.inr (eP r,a))))).prod
         (Measure.map (death passive) (Measure.pi fun a=>μ (.inr (passive,a))))) := by
  classical
  let ε : R⊕Unit↪P :=
    ⟨Sum.elim eP (fun _=>passive),by
      intro x y h
      cases x <;> cases y
      · exact congrArg Sum.inl (eP.injective h)
      · exact (hSep _ h).elim
      · exact (hSep _ h.symm).elim
      · congr 1⟩
  let ν (p : P) := Measure.map (death p) (Measure.pi fun a : A=>μ (.inr (p,a)))
  letI (p : P) : IsProbabilityMeasure (ν p) := isProbabilityMeasure_map (hD p).aemeasurable
  let α := Measure.pi (fun m=>μ (.inl (eN m)))
  let β := Measure.pi (fun r=>ν (eP r))
  let γ := Measure.pi (fun _ : Unit=>ν passive)
  letI : IsProbabilityMeasure α := by dsimp [α]; infer_instance
  letI : IsProbabilityMeasure β := by dsimp [β]; infer_instance
  have hFull := effective_used_named_and_port_lifetimes_preserve μ eN ε death hD
  have hSplit := measurePreserving_sumPiEquivProdPi (fun r : R⊕Unit=>ν (ε r))
  have hId : MeasurePreserving (id : (M→ℝ)→(M→ℝ)) α α := MeasurePreserving.id _
  have hAssoc := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc α β γ)
  have hUnit : MeasurePreserving (fun f : Unit→ℝ=>f ()) γ (ν passive) :=
    measurePreserving_piUnique (fun _ : Unit=>ν passive)
  letI : IsProbabilityMeasure γ := ⟨by simpa using hUnit.measure_preimage MeasurableSet.univ.nullMeasurableSet⟩
  have hId2 : MeasurePreserving (id : (M→ℝ)×(R→ℝ)→(M→ℝ)×(R→ℝ)) (α.prod β) (α.prod β) :=
    MeasurePreserving.id _
  exact (hId2.prod hUnit).comp (hAssoc.comp ((hId.prod hSplit).comp hFull))

#print axioms effective_used_named_active_and_passive_deaths_preserve
end
end JSP960.TrueFourCycle
