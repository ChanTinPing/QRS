module

public import ERGraphView
public import ERRandomMark
public import ERBandGuard
@[expose] public section

/-! Exact relation between the guarded stage and the random log of
the matched prefix. In particular conditioning precedes edge ordering. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l n h : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A} {r : ℝ}

def questions (t : ℕ) (x : Input l A k n) : Probe.Law (Message l A n t) :=
  if _ : Nonempty (Slots (n*B l) × A) then
    push (pins (uniform (Slots (n*B l) × A)) (Tables.colour labels) t x) some
  else SATGraph.atom none

theorem asks_same (t : ℕ) (w : History l A k n h) :
    askPorts h t w = questions t w.1 := by
  unfold askPorts questions
  split <;> rfl

def notebook (t : ℕ) (x : Input l A k n) :=
  push (questions t x) (fun o => ((fun i => (x i).1),o))

def displayLog {t : ℕ} (p : Visible (Z l) (B l) h n × Message l A n t) :=
  ((p.1.1,p.2),toGraph p.1.2)

omit [Fintype A] in
theorem display_inj (t : ℕ) :
    Function.Injective (displayLog (l:=l) (A:=A) (n:=n) (h:=h) (t:=t)) := by
  rintro ⟨⟨z,g⟩,o⟩ ⟨⟨z',g'⟩,o'⟩ e
  simp only [displayLog,Prod.mk.injEq] at e
  exact Prod.ext (Prod.ext e.1.1 (toGraph_inj e.2)) e.1.2

set_option maxHeartbeats 600000 in
theorem Buffer.screen_log (b : Buffer hd π rev n (n*B l-h) h r) (t : ℕ) :
    push (b.screen (pinKernel rev h n t)) displayLog =
      push (b.trial.logged (notebook t)) b.trial.loggedBase := by
  apply law_ext
  intro f
  simp only [avg_push,screen,avg_mix,SingleStage.logged,avg_joint,
    SingleStage.original,avg_stacked]
  apply congrArg (avg _)
  funext z
  have hn : Nonempty (BlankOrder rev (labels z.val.1) z.val.2) :=
    b.trial.matched_prefix z
  simp only [pinKernel,wire,avg_joint,visibleGraph,avg_push,graphLaw,dite_eq_left hn,
    asks_same,notebook,displayLog,order_graph b.invol]
  rfl

#print axioms Buffer.screen_log
end Response.ERLower.Macro
