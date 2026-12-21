module

public import ERResidualPredict
public import ERResidualPost
@[expose] public section

/-! A single joint observation, compared to the independent QRS
update with the same uncentered pre-offer multiplier. -/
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
  (p : Probe.Law A) (sym : ∀ a, p.w (rev a) = p.w a)
  {root : J} (fresh : Probe.Law (J → A)) (e : Fin t ≃ OtherPorts root)
  (test : UnitTest A) (F : (A → ℝ) →ᵇ ℝ) (hF : ∀ x, F x = test.val x)
  (T : ℕ) [NeZero T] (g : C(Channel A,ℝ))

def otherWord (e : Fin t ≃ OtherPorts root) (w : J → A) (i : Fin t) : A :=
  w (e i).val

def independentRead (root : J) :=
  avg (pinHistory M T) fun a =>
    let q := pinBelief M a
    g (uncentered M q) * independentTest M p fresh root F q

def realRead :=
  postRead M fresh (oldOffer M (otherWord e)) (fun w => w root) test T g

include sym hF in
theorem fresh_difference {G : ℝ} (hg : ∀ x, |g x| ≤ G) :
    |realRead M fresh e test T g - independentRead M p fresh F T g root| ≤
      jointGap M fresh (oldOffer M (otherWord e)) T g +
      G * avg (pinHistory M T) (fun a => rawError M p (openPacket rev fresh e)
        (fun w => w root) test (pinBelief M a)) := by
  let K := oldOffer M (otherWord e)
  let mid := preRead M fresh K (fun w => w root) test T g
  refine (abs_sub_le _ mid _).trans (add_le_add
    (pre_to_post M fresh K (fun w => w root) test T g) ?_)
  unfold mid preRead independentRead
  rw [← Reverse.avg_sub,← Probe.scale]
  apply Reverse.avg_abs
  intro a
  dsimp only
  rw [← mul_sub,abs_mul]
  refine mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _) |>.trans_eq ?_
  unfold rawError
  rw [predict_read M p sym fresh e test F hF]
  rfl

#print axioms fresh_difference
end Response.ERLower.Macro
