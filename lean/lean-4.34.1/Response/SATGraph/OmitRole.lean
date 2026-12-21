module

public import Response.SATGraph.Pivot
@[expose] public section

/-!
# No entropy charge for the new role

The same old-prefix law produces either observation. In the addition
experiment the visible graph is put back into the coordinates of the
larger graph, along with all public labels and masked pin answers. The
role is integrated out, not printed. The two sides below may use distinct
socket and bit alphabets.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite
open Pairing

theorem bit_forget {S I X D : Type} [Fintype S] [Fintype I] [Fintype X] [Fintype D]
    (q : Probe.Law X) (p : Probe.Law D) (f : D → X → Record S I) (r : BitLaw S I)
    (h : ∀ a, bitAvg r a = avg p (fun d => avg q (fun x => a (f d x))))
    (inj : ∀ d, Function.Injective (f d)) :
    Profile.entropy q ≤ bitEntropy r := by
  have e : r = mix p (fun d => push q (f d)) := by
    apply bit_ext
    intro a
    rw [h,bitAvg,avg_mix]
    simp only [avg_push]
  rw [e]
  exact entropy_forget q p f (fun d _ _ _ _ z => inj d z)

variable {W Z X Y L R U V A I : Type} [Fintype W] [Fintype Z] [Fintype X]
    [Fintype Y] [Fintype L] [Fintype R] [Fintype U] [Fintype V] [Fintype A] [Fintype I]
    {h m n : ℕ} [NeZero n]
    (τ : Probe.Law W) (q : Probe.Law Z) (μ : Probe.Law X) (p : Probe.Law A)
    (old : W → Fin n → Z) (x : W → Fin n → X)
    (left : Z → L → A) (right : Z → R → A)
    (g : X → Fin h → Bool × A) (y : Z → X → Y)
    (P : Z × (Fin m → A) → Prop)

def larger (F : Y × Graph ((L ⊕ R) ⊕ Fin h) → ℝ) :=
  avg (after (sample q p (Fin m)) (keep P)) (fun z =>
    avg (uniform (Pool flip (col (left z.1) (right z.1))
      ((deck (left z.1) (right z.1)).deal (pile z.2) (compatible _ _)).stock))
      (fun T => avg μ (fun a =>
        T.val.growing (g a) (fun G => F (y z.1 a,G)))))

variable
    (split : ∀ i, push τ (fun w => (old w i, x w i)) = joint q (fun _ => μ))
    (l' : W → U → A) (r' : W → V → A)
    (e : Fin n → ((L ⊕ R) ⊕ Fin h) ≃ (U ⊕ V))
    (he : ∀ w i a, col (l' w) (r' w) (e i a) =
      Sum.elim (col (left (old w i)) (right (old w i))) (g (x w i)) a)
    (send : Fin n → Y → I → Bool)
    (hp : bad (sample q p (Fin m)) P < 1)
    (fit : ∀ z, P z → ∀ a, pile z.2 a + h ≤ cap (left z.1) (right z.1) a)

def trialLaw := added l' r' (fun w i => left (old w i)) (fun w i => right (old w i))
  x g e he τ p (fun w i => send i (y (old w i) (x w i))) (prefixTest old P)

include split hp fit

omit [Fintype Y] in
theorem larger_mean (F : Record (U ⊕ V) I → ℝ) :
    bitAvg (trialLaw τ p old x left right g y P l' r' e he send) F =
    avg (uniform (Fin n)) (fun i => larger q μ p left right g y P
      (fun v => F (Graph.display (e i) (send i) v))) := by
  have hpos := (bad_context τ q μ p old x split P).trans_lt hp
  unfold trialLaw
  rw [addition_view _ _ _ _ _ _ _ _ _ _ _ _ hpos
    (fun z hz => fit (old z.1 z.2.1,z.2.2) hz) F]
  simp only [display_avg]
  let G := fun i (z : Z × (Fin m → A)) a =>
    avg (uniform (Pool flip (col (left z.1) (right z.1))
       ((deck (left z.1) (right z.1)).deal (pile z.2) (compatible _ _)).stock))
      (fun T => T.val.growing (g a) (fun H => F (Graph.display (e i) (send i) (y z.1 a,H))))
  refine (after_context τ q μ p old x split P hp G).trans ?_
  apply congrArg (avg _)
  funext i
  apply congrArg (avg _)
  funext z
  exact Probe.swap μ (uniform (Pool flip (col (left z.1) (right z.1))
      ((deck (left z.1) (right z.1)).deal (pile z.2) (compatible _ _)).stock))
    (fun a T => T.val.growing (g a)
      (fun H => F (Graph.display (e i) (send i) (y z.1 a,H))))

theorem omit_role (law : Probe.Law (Y × Graph ((L ⊕ R) ⊕ Fin h)))
    (mean : ∀ F, avg law F = larger q μ p left right g y P F)
    (inj : ∀ i, Function.Injective (send i)) :
    Profile.entropy law ≤ bitEntropy (trialLaw τ p old x left right g y P l' r' e he send) := by
  let F := fun i => Graph.display (e i) (send i)
  refine bit_forget law (uniform (Fin n)) F _ ?_
    (fun i => Graph.display_injective (e i) (send i) (inj i))
  intro f
  rw [larger_mean τ q μ p old x left right g y P split l' r' e he send hp fit]
  apply congrArg (avg _)
  funext i
  rw [mean]

end Response.SATGraph.Bipartite
