module

public import SATEnergyReadActualClause
public import SATEnergySameFullSelection
@[expose] public section

/-!
# The actual full signed-root law, read at one specified old clause

The original list has independent production reports with potentially
different laws at every slot. The other-sign list and the site's shared
proposal/tie data are in one background record. For a specified test
clause, splitting it out of the physical full selected law produces
exactly its old off-path selected law plus the two fresh endpoint
reports, with the sole remaining compatibility test.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

variable {Y Z E : Type} [Fintype Y] [Fintype Z] [Fintype E] {k : ℕ}

def splitOldClause (i : Fin (k+1)) (p : (Fin (k+1) → Y × Z) × E) :
    ((Fin k → Y × Z) × E) × Y × Z := ((Fin.removeNth i p.1,p.2),p.1 i)

variable (ℓ : Fin (k+1) → Probe.Law Y) (r : Fin (k+1) → Probe.Law Z) (bg : Probe.Law E)

def oldClauseLaw (i : Fin (k+1)) := joint (ℓ i) (fun _ => r i)

def originalRootLaw : Probe.Law ((Fin (k+1) → Y × Z) × E) :=
  joint (listedArm (oldClauseLaw ℓ r)) (fun _ => bg)

def offPathRaw (i : Fin (k+1)) : Probe.Law ((Fin k → Y × Z) × E) :=
  joint (listedArm (fun j => oldClauseLaw ℓ r (i.succAbove j))) (fun _ => bg)

theorem splitOldClause_raw (i : Fin (k+1)) :
    push (originalRootLaw ℓ r bg) (splitOldClause i) =
      relayProduct (offPathRaw ℓ r bg i) (ℓ i) (r i) := by
  apply law_ext
  intro f
  unfold originalRootLaw
  rw [avg_push,avg_joint]
  let q := oldClauseLaw ℓ r
  let D := listedArm (fun j => q (i.succAbove j))
  let g := fun p : (Y × Z) × (Fin k → Y × Z) => avg bg (fun e => f ((p.2,e),p.1))
  have h := congrArg (fun p : Probe.Law ((Y × Z) × (Fin k → Y × Z)) => avg p g)
    (listedArm_removeNth q i)
  rw [avg_push,avg_joint] at h
  change (avg (listedArm q) (fun a => avg bg (fun e => f ((Fin.removeNth i a,e),a i)))) = _
  rw [h,Probe.swap (q i) D]
  unfold relayProduct offPathRaw
  simp only [avg_joint]
  apply congrArg (avg D)
  funext a
  change (avg (q i) (fun yz => avg bg (fun e => f ((a,e),yz)))) =
      avg bg (fun e => avg (ℓ i) (fun y => avg (r i) (fun z => f ((a,e),y,z))))
  rw [Probe.swap (q i) bg]
  simp only [q,oldClauseLaw,avg_joint]

variable (lf : Y → Prop) (rf : Z → Prop) (SameSafe : E → Prop)

def noOppose {j : ℕ} (a : Fin j → Y × Z) := ∀ i, ¬(lf (a i).1 ∧ rf (a i).2)

def allRootLegal (p : (Fin (k+1) → Y × Z) × E) :=
  noOppose lf rf p.1 ∨ SameSafe p.2

def offPathLegal (p : (Fin k → Y × Z) × E) := noOppose lf rf p.1 ∨ SameSafe p.2

def offPathTrue (p : (Fin k → Y × Z) × E) := noOppose lf rf p.1 ∧ ¬SameSafe p.2

omit [Fintype Y] [Fintype Z] in
theorem noOppose_at_mark (i : Fin (k+1)) (a : Fin (k+1) → Y × Z) :
    noOppose lf rf a ↔ noOppose lf rf (Fin.removeNth i a) ∧ ¬(lf (a i).1 ∧ rf (a i).2) := by
  rw [noOppose,i.forall_iff_succAbove]
  exact and_comm

omit [Fintype Y] [Fintype Z] [Fintype E] in
theorem fullLegal_at_mark (i : Fin (k+1)) (p : (Fin (k+1) → Y × Z) × E) :
    allRootLegal lf rf SameSafe p ↔
      offPathLegal lf rf SameSafe (splitOldClause i p).1 ∧
        relayCompatibility (offPathTrue lf rf SameSafe) lf rf (splitOldClause i p) := by
  unfold allRootLegal offPathLegal relayCompatibility tripleEvent offPathTrue splitOldClause
  rw [noOppose_at_mark lf rf i]
  tauto

theorem splitOldClause_actual_selected (i : Fin (k+1))
    (h : 0 < eventMass (originalRootLaw ℓ r bg) (allRootLegal lf rf SameSafe)) :
    push (after (originalRootLaw ℓ r bg) (keep (allRootLegal lf rf SameSafe))) (splitOldClause i) =
      selectedRelay (after (offPathRaw ℓ r bg i) (keep (offPathLegal lf rf SameSafe)))
        (ℓ i) (r i) (offPathTrue lf rf SameSafe) lf rf := by
  let P := fun q : ((Fin k → Y × Z) × E) × Y × Z =>
    offPathLegal lf rf SameSafe q.1 ∧ relayCompatibility (offPathTrue lf rf SameSafe) lf rf q
  have he : allRootLegal lf rf SameSafe = fun p => P (splitOldClause i p) :=
    funext (fun p => propext (fullLegal_at_mark lf rf SameSafe i p))
  have hm : eventMass (relayProduct (offPathRaw ℓ r bg i) (ℓ i) (r i)) P =
      eventMass (originalRootLaw ℓ r bg) (allRootLegal lf rf SameSafe) := by
    rw [← splitOldClause_raw ℓ r bg i,he]
    exact avg_push _ _ _
  rw [he,select_push,splitOldClause_raw ℓ r bg i]
  exact full_compatibility_split _ _ _ _ _ _ _ (hm.symm ▸ h)

#print axioms splitOldClause_raw
#print axioms fullLegal_at_mark
#print axioms splitOldClause_actual_selected
end Response.SATModel.EnergyBridge
