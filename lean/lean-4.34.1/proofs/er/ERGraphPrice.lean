module

public import ERGraphFee
@[expose] public section

/-! The retained law has an exact price for physically marking
specified edges. The unscreened pin law pays only the guard loss. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l n h : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A} {r : ℝ}

theorem Buffer.screen_entropy (b : Buffer hd π rev n (n*B l-h) h r) (t : ℕ) :
    entropy (b.screen (pinKernel rev h n t)) =
      entropy (push (b.trial.logged (notebook t)) b.trial.loggedBase) := by
  rw [← b.screen_log]
  exact (entropy_push_eq (b.screen (pinKernel rev h n t)) displayLog
    (fun _ _ _ _ he => display_inj t he)).symm

def Buffer.marked (b : Buffer hd π rev n (n*B l-h) h r)
    (t : ℕ) (e : Fin (B l) ↪ Fin (n*B l-h)) :=
  push (b.trial.logged (notebook t)) (physicalTicket b.trial.loggedBase b.trial.loggedEnds e)

theorem Buffer.request_sym (b : Buffer hd π rev n (n*B l-h) h r) :
    ∀ a, b.trial.requests.w (rev a) = b.trial.requests.w a := by
  intro a
  change supply hd π (rev a) = supply hd π a
  exact b.sym a

def countsGood (hd : 0 < d) (π : Stars l A k) (rev : A → A) (h : ℕ) (r : ℝ)
    (z : Input l A k n) (counts : A → ℕ) :=
  stockOK hd π rev r z ∧ Band (marginal hd π) (2*(n*B l-h)) r counts

theorem Buffer.event_eq (b : Buffer hd π rev n (n*B l-h) h r) :
    ∀ z, b.trial.event z ↔ countsGood hd π rev h r z.1
      (Pairing.demand rev (Pairing.asks rev z.2)) := by
  intro z
  change bands hd π rev r z ↔ _
  unfold bands demandOK countsGood
  exact Iff.rfl

theorem Buffer.log_price (b : Buffer hd π rev n (n*B l-h) h r) {O : Type} [Fintype O]
    (K : Input l A k n → Probe.Law O) (e : Fin (B l) ↪ Fin (n*B l-h)) :
    entropy (push (b.trial.logged K) (physicalTicket b.trial.loggedBase b.trial.loggedEnds e)) =
      entropy (push (b.trial.logged K) b.trial.loggedBase) + singleMarks (n*B l-h) (B l) := by
  exact SingleStage.logged_entropy b.trial K e b.request_sym
    (countsGood hd π rev h r) b.event_eq

theorem Buffer.mark_price (b : Buffer hd π rev n (n*B l-h) h r)
    (t : ℕ) (e : Fin (B l) ↪ Fin (n*B l-h)) :
    entropy (b.marked t e) =
      entropy (b.screen (pinKernel rev h n t)) + singleMarks (n*B l-h) (B l) := by
  unfold Buffer.marked
  rw [b.screen_entropy]
  exact b.log_price _ e

theorem Buffer.mark_le (b : Buffer hd π rev n (n*B l-h) h r)
    (t : ℕ) (e : Fin (B l) ↪ Fin (n*B l-h)) {c : ℝ} (hc : 0 ≤ c) :
    entropy (withPins (tag hd l) (starStage hd π rev h) (publicPins hd π rev h) n t) +
      singleMarks (n*B l-h) (B l) ≤ entropy (b.marked t e) + guardFee A l n h t r c := by
  have guard := (b.pinned_bound t bits hc).reflect.weaken hc bits_inj
  rw [b.mark_price]
  unfold guardFee
  rw [add_right_comm,← add_assoc]
  exact add_le_add guard le_rfl

#print axioms Buffer.mark_le
end Response.ERLower.Macro
