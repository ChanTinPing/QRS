module

public import SATEnergyRelay
public import Response.SATGraph.Selection
@[expose] public section

/-!
# One fixed selected law, regrouped at any old marked clause

First impose all the off-path legality constraints; these depend only on
the off-path record. Then test the actual marked clause. This equals
conditioning the original three bare records on the intersection. Thus
the charge for different marked columns can be evaluated by different
factorizations of one full experiment, not independent surrogates.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

private theorem product_bit_keep {W : Type} [Fintype W] (P Q : W → Prop) (w : W) :
    (keep P).bit w*(keep Q).bit w = (keep (fun z => P z ∧ Q z)).bit w := by
  by_cases hx : P w <;> by_cases hy : Q w <;> simp [keep,hx,hy]

theorem after_intersection {W : Type} [Fintype W] (μ : Probe.Law W) (P Q : W → Prop)
    (h : 0 < eventMass μ (fun w => P w ∧ Q w)) :
    after (after μ (keep P)) (keep Q) = after μ (keep (fun w => P w ∧ Q w)) := by
  have hM : prob μ (keep P)*prob (after μ (keep P)) (keep Q) =
      prob μ (keep (fun w => P w ∧ Q w)) := by
    change prob μ (keep P)*avg (after μ (keep P)) (keep Q).bit =
      avg μ (keep (fun w => P w ∧ Q w)).bit
    rw [bayes]
    simp_rw [product_bit_keep]
  apply law_ext
  intro g
  apply mul_left_cancel₀ (show prob μ (keep (fun w => P w ∧ Q w)) ≠ 0 from h.ne')
  calc
    _ = prob μ (keep P)*(prob (after μ (keep P)) (keep Q)*avg (after (after μ (keep P)) (keep Q)) g) := by
      rw [← hM,mul_assoc]
    _ = avg μ (fun w => (keep (fun z => P z ∧ Q z)).bit w * g w) := by
      rw [bayes,bayes]
      simp_rw [← mul_assoc,product_bit_keep]
    _ = _ := (bayes μ (keep (fun z => P z ∧ Q z)) g).symm

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem full_compatibility_split (μ : Probe.Law X) (ν : Probe.Law Y) (ξ : Probe.Law Z)
    (offLegal oldTrue : X → Prop) (leftFalse : Y → Prop) (rightFalse : Z → Prop)
    (h : 0 < eventMass (relayProduct μ ν ξ)
      (fun p => offLegal p.1 ∧ relayCompatibility oldTrue leftFalse rightFalse p)) :
    after (relayProduct μ ν ξ)
      (keep (fun p => offLegal p.1 ∧ relayCompatibility oldTrue leftFalse rightFalse p)) =
      selectedRelay (after μ (keep offLegal)) ν ξ oldTrue leftFalse rightFalse := by
  rw [← after_intersection (relayProduct μ ν ξ) (fun p => offLegal p.1)
    (relayCompatibility oldTrue leftFalse rightFalse) h]
  unfold selectedRelay relayProduct
  rw [joint_after]

#print axioms after_intersection
#print axioms full_compatibility_split
end Response.SATModel.EnergyBridge
