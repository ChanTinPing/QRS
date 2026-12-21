module

public import ERReportStarPhysical
public import Response.SATGraph.Suffix
@[expose] public section

/-! Keeping only the old stock band does not condition the hidden
fresh star on good stock. The *actual whole* typed short prefix
is reconstructed from the independently retained old and fresh data. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} {l k j n : ℕ}
    (hd : 0 < d) (stars : Stars l A k) (i : Fin j) (z : Z l)
    (s : Fin (count z)) (p : Probe.Law A) (rev : A → A) (a : ℝ)

abbrev RealOldSeed (l k j n : ℕ) (A : Type) (z : Z l) :=
  (Input l A k j × (Fin (count z) → Star l A k z)) × (Fin n → A)

def realOldSeedLaw (hd : 0 < d) (stars : Stars l A k) (z : Z l) (p : Probe.Law A) :
    Probe.Law (RealOldSeed l k j n A z) :=
  SATGraph.joint
    (SATGraph.joint (inventory hd stars j) (fun _ => iid (stars z) (Fin (count z))))
    (fun _ => iid p (Fin n))

def rebuildTruePrefix (i : Fin j) (z : Z l) (s : Fin (count z))
    (o : RealOldSeed l k j n A z × Star l A k z) : Input l A k j × (Fin n → A) :=
  (replaceTrueStar i z s o.1.1.1 o.1.1.2 o.2,o.1.2)

def realOldSeedGuard (i : Fin j) (z : Z l) (s : Fin (count z))
    (p : Probe.Law A) (rev : A → A) (a : ℝ)
    (x : RealOldSeed l k j n A z) : Prop :=
  oldBandEvent (rev:=rev) (actualStarAddresses i z s) labels p a
    (rebuildTruePrefix i z s (x,x.1.2 s))

set_option maxHeartbeats 500000 in
theorem real_short_prefix_rebuild (hp : 0 < (tag hd l).w z) :
    prefixLaw (after (inventory hd stars j) (keep (fun x => (x i).1 = z))) p n =
      push (SATGraph.joint (realOldSeedLaw (j:=j) (n:=n) hd stars z p) (fun _ => stars z))
        (rebuildTruePrefix i z s) := by
  apply law_ext
  intro f
  rw [prefixLaw,SATGraph.avg_mix,avg_push,SATGraph.avg_joint]
  let F (x : Input l A k j) := avg (iid p (Fin n)) (fun r => f (x,r))
  have pref : (fun x : Input l A k j =>
      avg (push (iid p (Fin n)) (fun r => (x,r))) f) = F := by
    funext x
    rw [avg_push]
  rw [pref,actual_typed_inventory_cut_word hd stars i z hp s F]
  simp only [realOldSeedLaw,SATGraph.avg_joint]
  conv_lhs =>
    arg 2
    ext w
    rw [Probe.swap (iid (stars z) (Fin (count z))) (inventory hd stars j)]
  rw [Probe.swap (stars z) (inventory hd stars j)]
  apply congrArg (avg (inventory hd stars j))
  funext x
  rw [Probe.swap (stars z) (iid (stars z) (Fin (count z)))]
  apply congrArg (avg (iid (stars z) (Fin (count z))))
  funext o
  change (avg (stars z) fun w => avg (iid p (Fin n)) fun req =>
    f (replaceTrueStar i z s x o w,req)) = _
  rw [Probe.swap (stars z) (iid p (Fin n))]
  rfl

set_option maxHeartbeats 500000 in
theorem real_short_old_guard_rebuild (hp : 0 < (tag hd l).w z) :
    after (prefixLaw (after (inventory hd stars j) (keep (fun x => (x i).1 = z))) p n)
      (keep (oldBandEvent (rev:=rev) (actualStarAddresses i z s) labels p a)) =
    push (SATGraph.joint
      (after (realOldSeedLaw (j:=j) (n:=n) hd stars z p) (keep (realOldSeedGuard i z s p rev a)))
        (fun _ => stars z)) (rebuildTruePrefix i z s) := by
  rw [real_short_prefix_rebuild hd stars i z s p hp,← select_push]
  have event : (fun x : RealOldSeed l k j n A z × Star l A k z =>
      oldBandEvent (rev:=rev) (actualStarAddresses i z s) labels p a
        (rebuildTruePrefix i z s x)) = fun x => realOldSeedGuard i z s p rev a x.1 := by
    funext x
    exact replace_true_old_guard i z s x.1.1.1 x.1.1.2 x.2 (x.1.1.2 s) rev p a x.1.2
  rw [event,joint_after]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.real_short_prefix_rebuild
#print axioms Response.ERLower.ReportFixed.real_short_old_guard_rebuild
