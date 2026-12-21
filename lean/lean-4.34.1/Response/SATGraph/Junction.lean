module

public import Response.SATGraph.Unroll
@[expose] public section

/-!
# The two laws at the junction

Condition on the same event on old words and old requests in both
experiments. On repair, the new mark is a marginal product, not a
disclosure paid for by a union bound. On addition, the new mark comes
from the same latent block that made the requests.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite.Stage
open Pairing

variable {A Z X D Y L R J : Type} [Fintype A] [Fintype Z] [Fintype X] [Fintype D]
    [Fintype Y] [Fintype L] [Fintype R] {m h H b : ℕ}
    (B : Stage A Z Y L R m h H) (C : Batch A X D h)
    (layout : Fin b × Bool ≃ Fin h) (test : J → Z → Bool)
    [Fintype J] (μ : Probe.Law J) (t : ℕ)


def stub (v : Z × (Fin t → J)) :=
  (B.showLabel v.1,replies (fun j => test j v.1) v.2)

def headLaw := cross B.q (iid μ (Fin t))

omit [Fintype Y] in
theorem access {K : Type} [Fintype K] (r : Probe.Law K)
    (F : ∀ z, Pairing flip (col (B.left z) (B.right z)) → K → ℝ) :
    avg (after (sample (cross B.q r) B.p (Fin m)) (keep (augment B.event))) (fun z =>
      avg (uniform (Pool flip (col (B.left z.1.1) (B.right z.1.1))
        ((deck (B.left z.1.1) (B.right z.1.1)).deal (pile z.2) (compatible _ _)).stock))
        fun T => F z.1.1 T.val z.1.2) =
      avg B.prior (fun w => avg r (F (B.raw w) (B.state w))) := by
  rw [after_cross _ _ _ _ B.positive]
  rw [prior,avg_stacked,← avg_select B.positive]
  apply congrArg (avg _)
  funext z
  exact Probe.swap r (uniform (B.Match z)) (fun i T => F z.val.1 T.val i)

theorem plus_mean (F : (D × Y × Window.Transcript J t) × Graph ((L ⊕ R) ⊕ Fin h) → ℝ) :
    avg (B.plusLaw C layout test μ t) F =
      larger (B.headLaw μ t) C.μ B.p (fun z => B.left z.1) (fun z => B.right z.1)
        C.word (fun z x => (C.tag x,B.stub test t z)) (augment B.event) F := by
  rw [read_plus,larger]
  exact (B.access (iid μ (Fin t)) fun z P i => avg C.μ (fun x =>
    P.growing (C.word x) fun G => F ((C.tag x,B.stub test t (z,i)),G))).symm

def quiet := push (B.pairLaw C layout test μ t) Prod.snd

theorem pair_mean
    (F : D × (Y × Window.Transcript J t) × Graph (L ⊕ R) × (Fin b → pairSpace L R) → ℝ) :
    avg (B.pairLaw C layout test μ t) F =
      avg (push C.μ C.tag) fun d =>
        smaller (fun z => B.left z.1) (fun z => B.right z.1) (B.headLaw μ t)
          B.p (augment B.event) (B.stub test t) layout (fun v => F (d,v)) := by
  rw [read_pair,avg_push]
  let G := fun (w : B.Hidden) i (x : X) =>
    avg (iid B.p (Fin b)) fun a =>
      (B.state w).patch layout (request a) fun v => F (C.tag x,B.stub test t (B.raw w,i),v)
  have h (w : B.Hidden) := Probe.swap (iid μ (Fin t)) C.μ (G w)
  refine Eq.trans (congrArg (avg B.prior) (funext h)) ?_
  rw [Probe.swap]
  apply congrArg (avg C.μ)
  funext x
  exact (B.access (iid μ (Fin t)) fun z P i => avg (iid B.p (Fin b)) fun a =>
    P.patch layout (request a) fun v => F (C.tag x,B.stub test t (z,i),v)).symm

theorem quiet_mean (F : (Y × Window.Transcript J t) × Graph (L ⊕ R) ×
    (Fin b → pairSpace L R) → ℝ) :
    avg (B.quiet C layout test μ t) F =
      smaller (fun z => B.left z.1) (fun z => B.right z.1) (B.headLaw μ t)
        B.p (augment B.event) (B.stub test t) layout F := by
  rw [quiet,avg_push,pair_mean]
  dsimp only
  rw [avg_const]

theorem public_price :
    Profile.entropy (B.pairLaw C layout test μ t) =
      Profile.entropy (push C.μ C.tag) + Profile.entropy (B.quiet C layout test μ t) := by
  have he : B.pairLaw C layout test μ t =
      cross (push C.μ C.tag) (B.quiet C layout test μ t) := by
    apply law_ext
    intro F
    rw [pair_mean,cross,avg_joint]
    simp only [quiet_mean]
  rw [he,cross,chain,avg_const]

end Response.SATGraph.Bipartite.Stage
