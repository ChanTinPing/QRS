module

public import Response.SATGraph.Screens
@[expose] public section

/-!
# Unrolling both observation mixtures

Regroup the public posterior cells without changing the addresses of
the sampled pin queries. The same countable family of samplers (one per
pin length) is used on both sides.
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

open Window

theorem unroll (F : D → Y → B.Hidden → Window.Transcript J t → X → ℝ) :
    avg (B.indices C) (fun z =>
      avg (B.rooms C layout test z).base (fun w =>
        avg (pins μ (B.rooms C layout test z).query t w) fun v =>
          avg (B.rooms C layout test z).add.law fun x =>
            F z.1.val z.2.val.1 w.val v x.val)) =
    avg B.prior (fun w => avg (iid μ (Fin t)) (fun i => avg C.μ
      (fun x => F (C.tag x) (B.showLabel (B.raw w)) w
        (replies (fun j => test j (B.raw w)) i) x))) := by
  let G := fun (a : C.Part) (y : Y × Graph (L ⊕ R)) (w : B.Hidden) =>
    avg (iid μ (Fin t)) (fun i => avg (inCell C.μ C.tag a)
      (fun x => F a.val y.1 w (replies (fun j => test j (B.raw w)) i) x.val))
  have h : ∀ a y (w : B.Inside y),
      avg (pins μ (B.rooms C layout test (a,y)).query t w) (fun v =>
        avg (B.rooms C layout test (a,y)).add.law fun x =>
          F a.val y.val.1 w.val v x.val) = G a y.val w.val := by
    intro a y w
    have hp := pins_truth μ (fun j (v : B.Inside y) => test j (B.raw v.val)) w t
    unfold G
    rw [show pins μ (B.rooms C layout test (a,y)).query t w = _ from hp,avg_push]
    rfl
  rw [indices,cross,avg_joint]
  have hold (a : C.Part) :
      avg (active (push B.prior B.publicRow)) (fun y =>
        avg (B.rooms C layout test (a,y)).base (fun w =>
          avg (pins μ (B.rooms C layout test (a,y)).query t w) fun v =>
            avg (B.rooms C layout test (a,y)).add.law fun x =>
              F a.val y.val.1 w.val v x.val)) =
        avg B.prior (fun w => G a (B.publicRow w) w) := by
    simp only [h]
    exact label_avg B.prior B.publicRow (G a)
  simp only [hold]
  rw [Probe.swap]
  apply congrArg (avg _)
  funext w
  unfold G
  rw [Probe.swap]
  apply congrArg (avg _)
  funext i
  exact label_avg C.μ C.tag (fun a x =>
    F a (B.publicRow w).1 w (replies (fun j => test j (B.raw w)) i) x)

theorem read_plus (F : (D × Y × Window.Transcript J t) × Graph ((L ⊕ R) ⊕ Fin h) → ℝ) :
    avg (B.plusLaw C layout test μ t) F =
      avg B.prior (fun w => avg (iid μ (Fin t)) (fun i => avg C.μ
        (fun x => (B.state w).growing (C.word x) fun G =>
          F ((C.tag x,B.showLabel (B.raw w),replies (fun j => test j (B.raw w)) i),G)))) := by
  rw [plusLaw,Window.avg_big]
  exact B.unroll C layout test μ t (fun a y w v x =>
    (B.state w).growing (C.word x) fun G => F ((a,y,v),G))

theorem read_pair
    (F : D × (Y × Window.Transcript J t) × Graph (L ⊕ R) × (Fin b → pairSpace L R) → ℝ) :
    avg (B.pairLaw C layout test μ t) F =
      avg B.prior (fun w => avg (iid μ (Fin t)) (fun i => avg C.μ
        (fun x => avg (iid B.p (Fin b)) fun a =>
          (B.state w).patch layout (request a) fun G =>
          F (C.tag x,(B.showLabel (B.raw w),replies (fun j => test j (B.raw w)) i),G)))) := by
  rw [pairLaw,Window.avg_small]
  refine Eq.trans ?_ (B.unroll C layout test μ t (fun d y w v _ =>
    avg (iid B.p (Fin b)) fun a =>
      (B.state w).patch layout (request a) fun G => F (d,(y,v),G)))
  apply congrArg (avg _)
  funext z
  apply congrArg (avg _)
  funext w
  apply congrArg (avg _)
  funext v
  rw [avg_const]
  apply congrArg (avg _)
  funext a
  let _ := B.accepts w.val (asks flip (request a) ∘ layout.symm)
  rw [Pairing.patch_eq]
  rfl

end Response.SATGraph.Bipartite.Stage
