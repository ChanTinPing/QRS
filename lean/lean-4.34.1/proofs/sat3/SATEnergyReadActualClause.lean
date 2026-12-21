module

public import SATEnergyPhysicalHardLaw
public import SATEnergySameHistoryCover
public import Response.SATGraph.Suffix
@[expose] public section

/-!
# Read one tagged old clause without altering the other histories

The production laws of the old clauses can vary by tag. A literal
tagged slot is split off before any success conditioning, retaining
all other slots in their original deletion order. Pushforward of a
compatibility event then tests its exact translated predicate.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

variable {X : Type} [Fintype X]

theorem listedArm_removeNth {k : ℕ} (q : Fin (k+1) → Probe.Law X) (i : Fin (k+1)) :
    push (listedArm q) (fun a => (a i, Fin.removeNth i a)) =
      joint (q i) (fun _ => listedArm (fun j => q (i.succAbove j))) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (k+1) => X) i
  apply law_ext
  intro f
  rw [avg_push,avg_joint]
  unfold Probe.avg
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  have he : Fin.removeNth i (e (x,v)) = v :=
    Fin.removeNth_insertNth (α := fun _ : Fin (k+1) => X) i x v
  change (listedArm q).w (e (x,v)) * f ((e (x,v)) i,Fin.removeNth i (e (x,v))) =
      (q i).w x*((listedArm (fun j => q (i.succAbove j))).w v * f (x,v))
  rw [he]
  simp only [e,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,listedArm,← mul_assoc]
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem eventMass_disjoint (q : Probe.Law X) (P Q : X → Prop) (hd : ∀ x,P x → ¬Q x) :
    eventMass q (fun x => P x ∨ Q x) = eventMass q P + eventMass q Q := by
  unfold eventMass prob
  rw [← Probe.add]
  congr 1
  funext x
  by_cases hp : P x
  · simp [keep,hp,hd x hp]
  · by_cases hq : Q x <;> simp [keep,hp,hq]

theorem child_falseAlready_mass (q : Probe.Law X) (read : X → LocalChildClock) (r : ℕ) :
    eventMass q (fun x => (read x).falseAlready r) =
      eventMass q (fun x => (read x).hardFalse) + eventMass q (fun x => (read x).softOldFalse r) :=
  eventMass_disjoint q _ _ (fun x => (read x).hard_excludes_softOld r)

#print axioms listedArm_removeNth
#print axioms eventMass_disjoint
#print axioms child_falseAlready_mass
end Response.SATModel.EnergyBridge
