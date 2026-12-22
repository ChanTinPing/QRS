module

public import TrueFourCycleEffectivePortBlockSplit
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

def effectiveProdSigmaEquiv (P A : Type*) : P×A ≃ Sigma (fun _ : P=>A) where
  toFun x := ⟨x.1,x.2⟩
  invFun x := (x.1,x.2)
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

def effectivePhysicalPortCurry {P A : Type*} (x : P×A→ℝ) (p : P) (a : A) : ℝ := x (p,a)

theorem effective_physical_ports_curry_preserves {P A : Type*} [Fintype P] [Fintype A]
    (μ : P×A→Measure ℝ) [∀ x,IsProbabilityMeasure (μ x)] :
    MeasurePreserving effectivePhysicalPortCurry (Measure.pi μ)
      (Measure.pi (fun p=>Measure.pi (fun a=>μ (p,a)))) := by
  let e := effectiveProdSigmaEquiv P A
  let ν (s : Sigma (fun _ : P=>A)) := μ (e.symm s)
  have h₁ := measurePreserving_piCongrLeft ν e
  have h₂ := effective_sigma_block_split_preserves (fun _ : P=>A) ν
  have hSrc : (fun x : P×A=>ν (e x))=μ := funext (fun x=>by dsimp [ν]; rw [e.symm_apply_apply])
  rw [hSrc] at h₁
  have H := h₂.comp h₁
  change MeasurePreserving effectivePhysicalPortCurry _ _ at H
  exact H

/-- Exact direct interface for the routed effective key type:
named clocks plus one private exterior tape for each resource.
Measurable lifetime maps of the private blocks preserve independence
from all named clocks. -/
theorem effective_named_and_port_lifetimes_preserve {N P A : Type*}
    [Fintype N] [Fintype P] [Fintype A]
    (μ : N ⊕ (P×A)→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (death : P→(A→ℝ)→ℝ) (hD : ∀ p,Measurable (death p)) :
    MeasurePreserving
      (fun x=>(fun n=>x (.inl n),fun p=>death p (fun a=>x (.inr (p,a)))))
      (Measure.pi μ)
      ((Measure.pi fun n=>μ (.inl n)).prod
        (Measure.pi fun p=>Measure.map (death p) (Measure.pi fun a=>μ (.inr (p,a))))) := by
  let ν (p : P) := Measure.pi (fun a : A=>μ (.inr (p,a)))
  let f (x : P→A→ℝ) := fun p=>death p (x p)
  have hF : MeasurePreserving f (Measure.pi ν) (Measure.pi fun p=>Measure.map (death p) (ν p)) :=
    ⟨Measurable.of_eval (fun p=>(hD p).comp (measurable_pi_apply p)),
      effective_lifetime_map_of_independent_ports ν death hD⟩
  have hO := measurePreserving_sumPiEquivProdPi μ
  have hC := effective_physical_ports_curry_preserves (fun x : P×A=>μ (.inr x))
  have hId : MeasurePreserving (id : (N→ℝ)→(N→ℝ))
      (Measure.pi fun n=>μ (.inl n)) (Measure.pi fun n=>μ (.inl n)) :=
    MeasurePreserving.id _
  exact (hId.prod (hF.comp hC)).comp hO

#print axioms effective_named_and_port_lifetimes_preserve
end
end JSP960.TrueFourCycle
