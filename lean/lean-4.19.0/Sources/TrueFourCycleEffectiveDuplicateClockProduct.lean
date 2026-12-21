module

public import TrueFourCycleEffectiveDuplicateOrderSplit
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveSplitOrderedClock (p q : ℕ) :
    (Fin (p+q)→ℝ) ≃ᵐ (Fin p→ℝ)×(Fin q→ℝ) :=
  effectiveTapeCoordinateSplit finSumFinEquiv

theorem effective_split_ordered_clock_preserves {p q : ℕ}
    (μ : Fin (p+q)→Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] :
    MeasurePreserving (effectiveSplitOrderedClock p q) (Measure.pi μ)
      ((Measure.pi fun i : Fin p=>μ (Fin.castAdd q i)).prod
        (Measure.pi fun i : Fin q=>μ (Fin.natAdd p i))) := by
  let e := (finSumFinEquiv : Fin p⊕Fin q ≃ Fin (p+q))
  have h₁ := measurePreserving_piCongrLeft (fun z=>μ (e z)) e.symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun z=>μ (e z))
  simpa only [effectiveSplitOrderedClock,effectiveTapeCoordinateSplit,
    MeasurableEquiv.coe_trans,Equiv.apply_symm_apply,e,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right] using h₂.comp h₁

theorem effective_split_ordered_clock_inverse {p q : ℕ} (x : Fin p→ℝ) (y : Fin q→ℝ) :
    (effectiveSplitOrderedClock p q).symm (x,y)=Fin.append x y := by
  let e := effectiveSplitOrderedClock p q
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · funext i
    symm
    exact (effectiveTapeCoordinateSplit_left finSumFinEquiv (Fin.append x y) i).trans (by simp)
  · funext i
    symm
    exact (effectiveTapeCoordinateSplit_right finSumFinEquiv (Fin.append x y) i).trans (by simp)

theorem effective_append_clock_product_envelope {p q : ℕ}
    (μ : Fin (p+q)→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (P : (Fin p→ℝ)→ℝ) (Q : (Fin q→ℝ)→ℝ)
    (hP : ∀ x,0≤P x) (hQ : ∀ y,0≤Q y) (a b : ℝ)
    (hPInt : Integrable (fun x=>if EffectiveOrderedMarkWindow x p a b then P x else 0)
      (Measure.pi fun i : Fin p=>μ (Fin.castAdd q i)))
    (hQInt : Integrable (fun y=>if EffectiveOrderedMarkWindow y q a b then Q y else 0)
      (Measure.pi fun i : Fin q=>μ (Fin.natAdd p i)))
    (hInt : Integrable (fun z=>if EffectiveOrderedMarkWindow z (p+q) a b then
      P (effectiveSplitOrderedClock p q z).1*Q (effectiveSplitOrderedClock p q z).2 else 0) (Measure.pi μ)) :
    (∫ z, if EffectiveOrderedMarkWindow z (p+q) a b then
      P (effectiveSplitOrderedClock p q z).1*Q (effectiveSplitOrderedClock p q z).2 else 0 ∂Measure.pi μ) ≤
      (∫ x,if EffectiveOrderedMarkWindow x p a b then P x else 0 ∂Measure.pi (fun i : Fin p=>μ (Fin.castAdd q i))) *
      (∫ y,if EffectiveOrderedMarkWindow y q a b then Q y else 0 ∂Measure.pi (fun i : Fin q=>μ (Fin.natAdd p i))) := by
  let e := effectiveSplitOrderedClock p q
  let X := Measure.pi (fun i : Fin p=>μ (Fin.castAdd q i))
  let Y := Measure.pi (fun i : Fin q=>μ (Fin.natAdd p i))
  let U := fun x=>if EffectiveOrderedMarkWindow x p a b then P x else 0
  let V := fun y=>if EffectiveOrderedMarkWindow y q a b then Q y else 0
  let F := fun z=>if EffectiveOrderedMarkWindow z (p+q) a b then P (e z).1*Q (e z).2 else 0
  have hPres := effective_split_ordered_clock_preserves μ
  have hF : Integrable (F ∘ e.symm) (X.prod Y) :=
    ((hPres.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr hInt
  change (∫ z,F z ∂Measure.pi μ)≤(∫ x,U x ∂X)*(∫ y,V y ∂Y)
  rw [←(hPres.symm e).integral_comp' F,←integral_prod_mul]
  apply integral_mono_ae hF (Integrable.mul_prod hPInt hQInt)
  filter_upwards [] with z
  unfold Function.comp F
  rw [e.apply_symm_apply]
  rcases z with ⟨x,y⟩
  rw [show e.symm (x,y)=Fin.append x y from effective_split_ordered_clock_inverse x y]
  exact effective_append_nonnegative_weight_domination x y a b _ _ (hP x) (hQ y)

#print axioms effective_append_clock_product_envelope
end
end JSP960.TrueFourCycle
