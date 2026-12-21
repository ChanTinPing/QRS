module

public import ERStitchBits
public import ERMarkedSteps
public import ERShorter
@[expose] public section

/-! Specialization to the prefix with one block removed. Only the
ordered whole list supplies the marked entropy. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def splitEdges {m b : ℕ} (size : b < m) : Fin (m-b) ⊕ Fin b ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel size.le))

def packetView {l n t : ℕ} {A : Type} (z : Fin n → Z l)
    (p : Window.Transcript (Slots (n*B l) × A) t) : LabelLog l A n t := (z,some p)

variable {d : ℝ} {k l n h m : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A} {r : ℝ}
    [Nonempty A] [Nonempty (Slots (n*B l))]

theorem Buffer.log_label (b : Buffer hd π rev n m h r) (t : ℕ) :
    b.trial.wiredLabel t packetView = notebook t := by
  funext z
  apply law_ext
  intro F
  rw [SingleStage.wiredLabel,avg_push,notebook,avg_push,questions,
    dite_eq_left (by infer_instance),avg_push]
  rfl

variable {U : Type} [Fintype U] (u : Probe.Law U) (star : U → Fin (2*B l) → A)
    (layout : Fin (B l) × Bool ≃ Fin (2*B l))

def stitchFee (l n m t : ℕ) (A : Type) [Fintype A] (r c : ℝ) :=
  (exposure A l n m r + exposure A l n (m-B l) r) *
    (Fintype.card (MarkBits l A n t)*c) + Fintype.card (MarkBits l A n t)*Real.exp (-c)

theorem Buffer.packet_le (b : Buffer hd π rev n (n*B l-h) h r) (size : B l < n*B l-h)
    (t : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    entropy (b.marked t (SingleStage.lastEdges (splitEdges size))) ≤
      (b.shorter size).trial.repairEntropy u star layout t +
        stitchFee l n (n*B l-h) t A r c := by
  let a := b.shorter size
  have cmp := SingleStage.marked_to_row_dec a.trial u star layout b.trial
    (splitEdges size) rfl rfl rfl t packetView recordBits record_inj hc
  rw [a.log_label] at cmp
  have bd := bands_bad hd π rev b.invol b.sym b.blocks b.requests b.radius
  have ad := bands_bad hd π rev a.invol a.sym a.blocks a.requests a.radius
  unfold stitchFee
  rw [← add_assoc]
  exact cmp.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add bd ad) (by positivity))) le_rfl)

#print axioms Buffer.packet_le
end Response.ERLower.Macro
