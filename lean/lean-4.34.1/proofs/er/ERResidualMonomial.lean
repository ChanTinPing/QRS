module

public import ERResidualCompleteRow
@[expose] public section

/-! Remove the scaling of the posterior test on both the real
joint observation and the independent update. -/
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

variable {I S L W U V J : Type} {rev : A → A} {h t : ℕ}
  [Fintype I] [Fintype S] [Fintype W] [Fintype U] [Fintype V] [Fintype J] [DecidableEq J]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)
  (p : Probe.Law A)
  {root : J} (fresh : Probe.Law (J → A)) (e : Fin t ≃ OtherPorts root)
  (T : ℕ) [NeZero T] (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def observedMonomial :=
  let K := oldOffer M (otherWord e)
  avg (actualJointPinnedOffer M fresh K T) fun a =>
    let jointBelief := jointPost fresh K (pinBelief M a.1) a.2
    clippedMonomial j (push jointBelief (fun w => w.2 root)).w *
      g (uncentered M (push jointBelief Prod.fst))

theorem real_unscaled :
    testSize j * realRead M fresh e (unitMonomial j) T g.toContinuousMap =
      observedMonomial M fresh e T j g := by
  unfold realRead postRead observedMonomial
  rw [← Probe.scale]
  apply congrArg (avg _)
  funext a
  let jointBelief := jointPost fresh (oldOffer M (otherWord e)) (pinBelief M a.1) a.2
  have eq : push jointBelief (fun w => w.2 root) =
      push (push jointBelief Prod.snd) (fun w => w root) := by
    apply law_ext
    intro f
    rw [avg_push,avg_push,avg_push]
  dsimp only [newTest,unitMonomial]
  rw [eq]
  have pos := testSize_pos j
  change testSize j * (g _ * (_ / testSize j)) = _ * g _
  rw [mul_left_comm,mul_div_cancel₀ _ pos.ne',mul_comm]

theorem independent_unscaled (root : J) :
    testSize j * independentRead M p fresh (scaledMonomial j) T g.toContinuousMap root =
      independentRead M p fresh (clippedMonomial j) T g.toContinuousMap root := by
  unfold independentRead
  rw [← Probe.scale]
  apply congrArg (avg _)
  funext a
  dsimp only
  rw [mul_left_comm]
  apply congrArg (_ * ·)
  unfold independentTest
  rw [← Probe.scale]
  apply congrArg (avg _)
  funext x
  simp only [massTest,scaledMonomial,_root_.smul_apply,smul_eq_mul]
  rw [mul_left_comm,← mul_assoc (testSize j),mul_inv_cancel₀ (testSize_pos j).ne',one_mul]

#print axioms real_unscaled
#print axioms independent_unscaled
end Response.ERLower.Macro
