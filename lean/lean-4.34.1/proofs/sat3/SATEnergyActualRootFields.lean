module

public import SATEnergyActualSelectedRoot
@[expose] public section

/-!
# The actual root field change when testing an old labelled clause

The old opposite-sign list and the same-sign record are produced under
their original independent laws. The no-hit arm probabilities are
computed from these actual lists. Removing a *specified* occurrence
removes precisely its factor, while the other-sign mass does not move.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

variable {Y Z E : Type} [Fintype Y] [Fintype Z] [Fintype E]

def noOppArm {k : ℕ} (ℓ : Fin k → Probe.Law Y) (r : Fin k → Probe.Law Z)
    (lf : Y → Prop) (rf : Z → Prop) :=
  ∏ i, (1-eventMass (ℓ i) lf*eventMass (r i) rf)

theorem actual_noOppArm {k : ℕ} (ℓ : Fin k → Probe.Law Y) (r : Fin k → Probe.Law Z)
    (lf : Y → Prop) (rf : Z → Prop) :
    eventMass (listedArm (fun i => joint (ℓ i) (fun _ => r i))) (noOppose lf rf) =
      noOppArm ℓ r lf rf := by
  unfold noOppose noOppArm
  refine (listedArm_no_hit (fun i : Fin k => joint (ℓ i) (fun _ => r i))
    (fun (_ : Fin k) (a : Y × Z) => ¬(lf a.1 ∧ rf a.2))).trans ?_
  apply prod_congr rfl
  intro i _
  rw [eventMass_complement,eventMass_product (ℓ i) (r i) lf rf]

theorem noOppArm_marked {k : ℕ} (ℓ : Fin (k+1) → Probe.Law Y) (r : Fin (k+1) → Probe.Law Z)
    (lf : Y → Prop) (rf : Z → Prop) (i : Fin (k+1)) :
    noOppArm ℓ r lf rf = noOppArm (fun j => ℓ (i.succAbove j)) (fun j => r (i.succAbove j)) lf rf *
      (1-eventMass (ℓ i) lf*eventMass (r i) rf) := by
  unfold noOppArm
  rw [Fin.prod_univ_succAbove _ i,mul_comm]

variable {k : ℕ} (ℓ : Fin (k+1) → Probe.Law Y) (r : Fin (k+1) → Probe.Law Z)
    (bg : Probe.Law E) (lf : Y → Prop) (rf : Z → Prop) (SameSafe : E → Prop)

theorem rootFullLegal_mass :
    eventMass (originalRootLaw ℓ r bg) (allRootLegal lf rf SameSafe) =
      fieldW (noOppArm ℓ r lf rf) (eventMass bg SameSafe) := by
  change eventMass (joint (listedArm (fun j => joint (ℓ j) (fun _ => r j))) (fun _ => bg))
    (rootCompatible (noOppose lf rf) SameSafe) = _
  rw [rootCompatible_mass,actual_noOppArm]

theorem offPathSelectedTrue_mass (i : Fin (k+1))
    (hp : 0 < fieldW (noOppArm (fun j => ℓ (i.succAbove j)) (fun j => r (i.succAbove j)) lf rf)
      (eventMass bg SameSafe)) :
    eventMass (after (offPathRaw ℓ r bg i) (keep (offPathLegal lf rf SameSafe)))
      (offPathTrue lf rf SameSafe) =
      fieldV (noOppArm (fun j => ℓ (i.succAbove j)) (fun j => r (i.succAbove j)) lf rf)
        (eventMass bg SameSafe) := by
  let q := listedArm (fun j => joint (ℓ (i.succAbove j)) (fun _ => r (i.succAbove j)))
  have he : eventMass q (noOppose lf rf) =
      noOppArm (fun j => ℓ (i.succAbove j)) (fun j => r (i.succAbove j)) lf rf :=
    actual_noOppArm _ _ lf rf
  have h' := (rootSelected_hardSoft q bg (noOppose lf rf) SameSafe (by rwa [he])).2.1
  rw [he] at h'
  exact h'

theorem rootField_actual_mark (i : Fin (k+1)) :
    fieldU (noOppArm ℓ r lf rf) (eventMass bg SameSafe) =
      fieldU (noOppArm (fun j => ℓ (i.succAbove j)) (fun j => r (i.succAbove j)) lf rf *
        (1-eventMass (ℓ i) lf*eventMass (r i) rf)) (eventMass bg SameSafe) := by
  rw [noOppArm_marked ℓ r lf rf i]

#print axioms actual_noOppArm
#print axioms rootFullLegal_mass
#print axioms offPathSelectedTrue_mass
#print axioms rootField_actual_mark
end Response.SATModel.EnergyBridge
