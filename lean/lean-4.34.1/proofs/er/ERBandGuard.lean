module

public import ERBandPins
@[expose] public section

/-! Any physical record of a buffered prefix has the same exception
cost. This applies before decoding, so the guard spends no entropy
on revealing a hidden stock vector. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem record_guard (p : Probe.Law X) (event : X → Prop) (ok : bad p event < 1)
    (K : X → Probe.Law Y) (e : Y → I → Bool) {c : ℝ} (hc : 0 ≤ c) :
    ShortOrder e c (SATGraph.mix (select p event ok) (fun x => K x.val))
      (SATGraph.mix p K) (bad p event * (Fintype.card I*c)) := by
  have eq : SATGraph.mix (select p event ok) (fun x => K x.val) =
      SATGraph.mix (push (select p event ok) Subtype.val) K := by
    apply law_ext
    intro f
    rw [avg_mix,avg_mix,avg_push]
  rw [eq,select_image]
  exact ShortOrder.restrict p (keep event) K hc

variable {d : ℝ} {k l n h : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A} {r : ℝ}
    (b : Buffer hd π rev n (n*B l-h) h r)

def Buffer.screen (b : Buffer hd π rev n (n*B l-h) h r)
    (K : History l A k n h → Probe.Law Y) :=
  SATGraph.mix (select _ _ b.trial.positive) (fun x => K x.val)

theorem Buffer.screen_bound (b : Buffer hd π rev n (n*B l-h) h r)
    (K : History l A k n h → Probe.Law Y) (e : Y → I → Bool) {c : ℝ} (hc : 0 ≤ c) :
    ShortOrder e c (b.screen K) (SATGraph.mix (originalPrefix hd π h n) K)
      (exposure A l n (n*B l-h) r * (Fintype.card I*c)) := by
  exact (record_guard _ _ b.trial.positive K e hc).mono (mul_le_mul_of_nonneg_right
    (bands_bad hd π rev b.invol b.sym b.blocks b.requests b.radius) (by positivity))

theorem Buffer.pinned_bound (b : Buffer hd π rev n (n*B l-h) h r)
    (t : ℕ) (e : Visible (Z l) (B l) h n × Message l A n t → I → Bool)
    {c : ℝ} (hc : 0 ≤ c) :
    ShortOrder e c (b.screen (pinKernel rev h n t))
      (withPins (tag hd l) (starStage hd π rev h) (publicPins hd π rev h) n t)
      (exposure A l n (n*B l-h) r * (Fintype.card I*c)) := by
  rw [← pinned_view]
  exact b.screen_bound _ e hc

#print axioms Buffer.pinned_bound
end Response.ERLower.Macro
