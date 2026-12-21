module

public import ERReportOldGuardFactor
public import ERReportStarSiblings
@[expose] public section

/-! After the actual public degree and old-only guard, every read of the
retained labelled inventory and requests (including a random old pool
and old pins) is independent of the whole true fresh star word. This is
a factorization of a joint law, not an agreement of separate marginals. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A O : Type} [Fintype A] [Fintype O] {d : ℝ} {l k j n : ℕ}
    (hd : 0 < d) (stars : Stars l A k) (i : Fin j) (z : Z l)
    (s : Fin (count z)) (p : Probe.Law A) (rev : A → A) (a : ℝ)

def shortKeptLabel
    (x : RealOldSeed l k j n A z) : OldSlots (actualStarAddresses i z s) → A :=
  keptWord (actualStarAddresses i z s) (labels
    (replaceTrueStar i z s x.1.1 x.1.2 (x.1.2 s)))

set_option maxHeartbeats 950000 in
theorem actual_short_joint_old_kernel_fresh_word
    (E : (OldSlots (actualStarAddresses i z s) → A) → (Fin n → A) → Probe.Law O)
    (hp : 0 < (tag hd l).w z) :
    let old := after (realOldSeedLaw (j:=j) (n:=n) hd stars z p)
      (keep (realOldSeedGuard i z s p rev a))
    let q := after (prefixLaw (after (inventory hd stars j) (keep (fun x => (x i).1 = z))) p n)
      (keep (oldBandEvent (rev:=rev) (actualStarAddresses i z s) labels p a))
    SATGraph.mix q (fun x =>
      push (E (keptWord (actualStarAddresses i z s) (labels x.1)) x.2)
        (fun o => (o,fun b : Fin (z.val+1) => labels x.1 (physicalStarPort i z s b)))) =
    SATGraph.joint (SATGraph.mix old (fun x => E (shortKeptLabel i z s x) x.2))
      (fun _ => push (stars z) (fun w b => (w b).tag)) := by
  dsimp only
  rw [real_short_old_guard_rebuild hd stars i z s p rev a hp]
  apply law_ext
  intro F
  rw [SATGraph.avg_mix,avg_push,SATGraph.avg_joint,SATGraph.avg_joint,SATGraph.avg_mix]
  apply congrArg (avg (after (realOldSeedLaw (j:=j) (n:=n) hd stars z p)
    (keep (realOldSeedGuard i z s p rev a))))
  funext x
  have kept (w : Star l A k z) :
      keptWord (actualStarAddresses i z s) (labels (replaceTrueStar i z s x.1.1 x.1.2 w)) =
        shortKeptLabel i z s x :=
    replace_true_old_word i z s x.1.1 x.1.2 w (x.1.2 s)
  have fresh (w : Star l A k z) :
      (fun b : Fin (z.val+1) => labels (replaceTrueStar i z s x.1.1 x.1.2 w)
        (physicalStarPort i z s b)) = fun b => (w b).tag := by
    funext b
    exact replace_true_port_read i z s x.1.1 x.1.2 w b
  change (avg (stars z) fun w =>
    avg (push (E (keptWord (actualStarAddresses i z s) (labels
      (replaceTrueStar i z s x.1.1 x.1.2 w))) x.2) (fun o =>
        (o,fun b => labels (replaceTrueStar i z s x.1.1 x.1.2 w) (physicalStarPort i z s b)))) F) = _
  simp_rw [kept,fresh,avg_push]
  exact Probe.swap (stars z) (E (shortKeptLabel i z s x) x.2) _

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_short_joint_old_kernel_fresh_word
