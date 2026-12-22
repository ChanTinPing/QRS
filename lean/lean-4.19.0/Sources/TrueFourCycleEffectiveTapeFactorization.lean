module

public import TrueFourCycleEffectivePathDeadlines
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

def effectiveTapeCoordinateSplit {I J K : Type*} (e : J ⊕ K ≃ I) :
    (I→ℝ) ≃ᵐ (J→ℝ) × (K→ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _=>ℝ) e.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ))

theorem effectiveTapeCoordinateSplit_preserves {I J K : Type*} [Fintype I]
    [Fintype J] [Fintype K] (e : J ⊕ K ≃ I)
    (μ : I→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (effectiveTapeCoordinateSplit e) (Measure.pi μ)
      ((Measure.pi fun j=>μ (e (.inl j))).prod (Measure.pi fun k=>μ (e (.inr k)))) := by
  have h₁ := measurePreserving_piCongrLeft (fun z=>μ (e z)) e.symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun z=>μ (e z))
  simpa only [effectiveTapeCoordinateSplit,MeasurableEquiv.coe_trans,Equiv.apply_symm_apply]
    using h₂.comp h₁

theorem effectiveTapeCoordinateSplit_left {I J K : Type*} (e : J ⊕ K ≃ I)
    (x : I→ℝ) (j : J) :
    (effectiveTapeCoordinateSplit e x).1 j=x (e (.inl j)) := by
  change MeasurableEquiv.piCongrLeft (fun _=>ℝ) e.symm x (.inl j) = x (e (.inl j))
  rw [←e.symm_apply_apply (.inl j),MeasurableEquiv.piCongrLeft_apply_apply]
  simp

theorem effectiveTapeCoordinateSplit_right {I J K : Type*} (e : J ⊕ K ≃ I)
    (x : I→ℝ) (k : K) :
    (effectiveTapeCoordinateSplit e x).2 k=x (e (.inr k)) := by
  change MeasurableEquiv.piCongrLeft (fun _=>ℝ) e.symm x (.inr k) = x (e (.inr k))
  rw [←e.symm_apply_apply (.inr k),MeasurableEquiv.piCongrLeft_apply_apply]
  simp

/-- Product of left and right conditional weights may be averaged as a
product of marginals exactly when they read disjoint mark coordinates. -/
theorem effective_integral_disjoint_mark_weights {I : Type*} [Fintype I]
    (μ : I→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : I→Prop) [DecidablePred p]
    (f : (Subtype p→ℝ)→ℝ) (g : ({i // ¬p i}→ℝ)→ℝ) :
    (∫ x : I→ℝ, f (fun i : Subtype p=>x i)*g (fun i : {i // ¬p i}=>x i) ∂Measure.pi μ) =
      (∫ x, f x ∂Measure.pi fun i : Subtype p=>μ i) *
      (∫ y, g y ∂Measure.pi fun i : {i // ¬p i}=>μ i) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _=>ℝ) p
  have hp : MeasurePreserving e (Measure.pi μ)
      ((Measure.pi fun i : Subtype p=>μ i).prod (Measure.pi fun i : {i // ¬p i}=>μ i)) :=
    measurePreserving_piEquivPiSubtypeProd μ p
  change (∫ x, f (e x).1*g (e x).2 ∂Measure.pi μ)=_
  rw [hp.integral_comp' (fun y=>f y.1*g y.2)]
  exact integral_prod_mul f g

#print axioms effectiveTapeCoordinateSplit_preserves
#print axioms effective_integral_disjoint_mark_weights
end
end JSP960.TrueFourCycle
