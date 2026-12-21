module

public import ERResidualJoint
public import Response.SATGraph.OpenReport
public import Response.ER.Priced
@[expose] public section

/-! The old multiplier and the fresh test both see the same report.
First replace only the multiplier, leaving the true free letter alone. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins
variable {I S L W U V O F : Type} {rev : A → A} {h : ℕ}
  [Fintype I] [Fintype S] [Fintype W] [Fintype U] [Fintype V] [Fintype O] [Fintype F]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)
  (fresh : Probe.Law F) (K : W → F → Probe.Law O)
  (letter : F → A) (test : UnitTest A)

def jointPost (q : Probe.Law W) (o : O) :=
  Response.SATGraph.posterior (Response.SATGraph.joint q (fun _ => fresh)) (jointOfferKernel K) o

def newTest (q : Probe.Law W) (o : O) :=
  test.val (push (push (jointPost fresh K q o) Prod.snd) letter).w

def offered (q : Probe.Law W) :=
  informed fresh (fun u => mix q (fun w => K w u)) (fun v => test.val (push v letter).w)

omit [Nonempty A] in
theorem offered_eq (q : Probe.Law W) :
    avg (mix (Response.SATGraph.joint q (fun _ => fresh)) (jointOfferKernel K))
      (newTest fresh K letter test q) = offered fresh K letter test q := by
  unfold offered informed
  rw [← common_offer_location_fresh]
  let out := mix (Response.SATGraph.joint q (fun _ => fresh)) (jointOfferKernel K)
  apply Finset.sum_congr rfl
  intro o _
  obtain hzero|hpos := (out.nonneg o).eq_or_lt
  · rw [← hzero,zero_mul,zero_mul]
  · unfold newTest jointPost
    rw [common_offer_fresh_posterior q fresh K o hpos]

variable (T : ℕ) [NeZero T] (g : C(Channel A,ℝ))

def postRead :=
  avg (actualJointPinnedOffer M fresh K T) fun a =>
    let q := pinBelief M a.1
    g (uncentered M (push (jointPost fresh K q a.2) Prod.fst)) *
      newTest fresh K letter test q a.2

def preRead :=
  avg (pinHistory M T) fun a =>
    let q := pinBelief M a
    g (uncentered M q) * offered fresh K letter test q

theorem pre_to_post :
    |postRead M fresh K letter test T g - preRead M fresh K letter test T g| ≤
      jointGap M fresh K T g := by
  have eq : preRead M fresh K letter test T g =
      avg (actualJointPinnedOffer M fresh K T) (fun a =>
        g (uncentered M (pinBelief M a.1)) * newTest fresh K letter test (pinBelief M a.1) a.2) := by
    unfold preRead actualJointPinnedOffer
    rw [avg_stacked]
    apply congrArg (avg (pinHistory M T))
    funext a
    dsimp only
    rw [Probe.scale,offered_eq]
  rw [eq,postRead,← Reverse.avg_sub]
  apply Reverse.avg_abs
  intro a
  dsimp only
  rw [← sub_mul,abs_mul,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) (test.bounded _)

#print axioms pre_to_post
end Response.ERLower.Macro
