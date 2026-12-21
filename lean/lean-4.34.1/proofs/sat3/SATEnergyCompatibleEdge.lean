module

public import SATEnergyFiniteReportCover
public import Response.SATGraph.Suffix
@[expose] public section

/-!
# Edge gluing with exact conditional independence at its two warning bits

The two full bare-side reports need not have independent bits after
compatibility. But conditional on the actual compatible bit pair, the
two reports have the product of their cavity conditional laws. Both
observations therefore remain refinable without changing old finite
marginals if their two outgoing bit readouts are retained.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem after_product_events (μ : Probe.Law X) (ν : Probe.Law Y)
    (P : X → Prop) (Q : Y → Prop) (hp : 0 < eventMass μ P) (hq : 0 < eventMass ν Q) :
    after (joint μ (fun _ => ν)) (keep (fun p => P p.1 ∧ Q p.2)) =
      joint (after μ (keep P)) (fun _ => after ν (keep Q)) := by
  have hm : prob (joint μ (fun _ => ν)) (keep (fun p => P p.1 ∧ Q p.2)) =
      prob μ (keep P)*prob ν (keep Q) := eventMass_product μ ν P Q
  have hb : 0 < prob (joint μ (fun _ => ν)) (keep (fun p => P p.1 ∧ Q p.2)) :=
    hm.symm ▸ mul_pos hp hq
  apply law_weights
  intro p
  unfold after
  have hp' : 0 < prob μ (keep P) := hp
  have hq' : 0 < prob ν (keep Q) := hq
  rw [dite_eq_left hb,dite_eq_left hp',dite_eq_left hq']
  dsimp only
  rw [hm,mul_inv_rev]
  rcases p with ⟨x,y⟩
  by_cases hx : P x <;> by_cases hy : Q y <;> simp [SATGraph.joint,keep,hx,hy]
  ring

def compatibleEdge (μ : Probe.Law X) (ν : Probe.Law Y) (bl : X → Bool) (br : Y → Bool) :=
  after (joint μ (fun _ => ν)) (keep (fun p => ¬(bl p.1 = true ∧ br p.2 = true)))

theorem actual_edge_given_bits (μ : Probe.Law X) (ν : Probe.Law Y) (bl : X → Bool) (br : Y → Bool)
    (i j : Bool) (hij : ¬(i = true ∧ j = true))
    (hp : 0 < eventMass μ (fun x => bl x = i)) (hq : 0 < eventMass ν (fun y => br y = j)) :
    after (compatibleEdge μ ν bl br) (keep (fun p => bl p.1 = i ∧ br p.2 = j)) =
      joint (after μ (keep (fun x => bl x = i))) (fun _ => after ν (keep (fun y => br y = j))) := by
  let P := fun p : X × Y => ¬(bl p.1 = true ∧ br p.2 = true)
  let Q := fun p : X × Y => bl p.1 = i ∧ br p.2 = j
  have hsub (p : X × Y) (h : Q p) : P p := by
    unfold P
    exact fun h' => hij ⟨h.1.symm.trans h'.1,h.2.symm.trans h'.2⟩
  have he : (fun p => P p ∧ Q p) = Q :=
    funext (fun p => propext ⟨And.right,fun h => ⟨hsub p h,h⟩⟩)
  have hpos : 0 < eventMass (joint μ (fun _ => ν)) Q := by
    unfold Q
    rw [eventMass_product μ ν (fun x => bl x = i) (fun y => br y = j)]
    exact mul_pos hp hq
  change after (after (joint μ (fun _ => ν)) (keep P)) (keep Q) = _
  rw [after_intersection _ P Q (he.symm ▸ hpos),he]
  exact after_product_events μ ν _ _ hp hq

variable {X' Y' : Type} [Fintype X'] [Fintype Y']

theorem joint_push_two (μ : Probe.Law X) (ν : Probe.Law Y) (f : X → X') (g : Y → Y') :
    push (joint μ (fun _ => ν)) (Prod.map f g) =
      joint (push μ f) (fun _ => push ν g) := by
  apply law_ext
  intro h
  simp only [avg_push,avg_joint,Prod.map_apply]

theorem compatibleEdge_project (μ : Probe.Law X) (ν : Probe.Law Y) (f : X → X') (g : Y → Y')
    (bl : X' → Bool) (br : Y' → Bool) :
    push (compatibleEdge μ ν (bl ∘ f) (br ∘ g)) (Prod.map f g) =
      compatibleEdge (push μ f) (push ν g) bl br := by
  let t := fun p : X' × Y' => ¬(bl p.1 = true ∧ br p.2 = true)
  change push (after (joint μ (fun _ => ν)) (keep (fun p => t (Prod.map f g p)))) (Prod.map f g) =
    after (joint (push μ f) (fun _ => push ν g)) (keep t)
  rw [select_push, joint_push_two]

#print axioms after_product_events
#print axioms actual_edge_given_bits
#print axioms compatibleEdge_project
end Response.SATModel.EnergyBridge
