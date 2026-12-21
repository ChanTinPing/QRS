module

public import ERResidualJointLimit
public import ERResidualSocket
@[expose] public section

/-! Read the weighted socket price on the post-attachment channel
as well. This pays only the drift on that same joint experiment. -/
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

variable {I S L W U V F O : Type} {rev : A → A} {h t : ℕ}
  [Fintype I] [Fintype S] [Fintype W] [Fintype U] [Fintype V] [Fintype F] [Fintype O]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)

  (fresh : Probe.Law F) (K : W → F → Probe.Law O) (T : ℕ) [NeZero T]

def postPrice (f : (Channel A) →ᵇ ℝ) :=
  avg (actualJointPinnedOffer M fresh K T) fun a =>
    f (uncentered M (push (jointPost fresh K (pinBelief M a.1) a.2) Prod.fst))

theorem price_motion (f : (Channel A) →ᵇ ℝ) :
    |avg (pinHistory M T) (fun a => f (uncentered M (pinBelief M a))) -
      postPrice M fresh K T f| ≤ jointGap M fresh K T f.toContinuousMap := by
  have prior : avg (pinHistory M T) (fun a => f (uncentered M (pinBelief M a))) =
      avg (actualJointPinnedOffer M fresh K T) (fun a => f (uncentered M (pinBelief M a.1))) := by
    rw [actualJointPinnedOffer,avg_stacked]
    simp only [avg_const]
  rw [prior,postPrice,← Reverse.avg_sub]
  exact abs_avg _ _

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (π : Stars l A k) (a : A →₀ ℕ)
    (g : (Channel A) →ᵇ ℝ) (t : FactoryPort l)

omit [Fintype S] [Nonempty A] [Nonempty S] in
theorem socket_at_belief (q : Probe.Law W) :
    socketPrice hd π rev a g t (uncentered M q) = g (uncentered M q) *
      independentTest M (marginal hd π) (tagWord π t.1) t.2 (clippedMonomial a) q := by
  rw [mul_comm]
  change (∫ y, massTest (macroRaw hd π rev t) (clippedMonomial a) y ∂Measure.pi
    (fun _ : OtherPorts t.2 => atoms (uniform I) (beliefVector M q))) * g (uncentered M q) = _
  rw [pi_atoms,atoms_read]
  rfl

theorem return_motion :
    |independentRead M (marginal hd π) (tagWord π t.1) (clippedMonomial a) T g.toContinuousMap t.2 -
      postPrice M fresh K T (socketPrice hd π rev a g t)| ≤
      jointGap M fresh K T (socketPrice hd π rev a g t).toContinuousMap := by
  have h := price_motion M fresh K T (socketPrice hd π rev a g t)
  simp_rw [socket_at_belief] at h
  exact h

#print axioms return_motion
end Response.ERLower.Macro
