module

public import Response.SATGraph.PaidAddition
@[expose] public section

/-!
# Conditioning with an unnamed fresh role

Deleting a designated role is allowed to permute pin addresses. We only
ask for the joint distribution of the old state and the removed word, for
each fixed role. In particular there is no joint independence requirement
across different deletions. After accepting an old-prefix test, the old law
is common and the hidden fresh word is still independent of it.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W X Z A : Type} [Fintype W] [Fintype X] [Fintype Z] [Fintype A]
    {n m : ℕ} [NeZero n]
    (τ : Probe.Law W) (q : Probe.Law Z) (μ : Probe.Law X) (p : Probe.Law A)
    (old : W → Fin n → Z) (x : W → Fin n → X)
    (split : ∀ i, push τ (fun w => (old w i, x w i)) = joint q (fun _ => μ))

def prefixTest (P : Z × (Fin m → A) → Prop) (z : W × Fin n × (Fin m → A)) :=
  P (old z.1 z.2.1, z.2.2)

include split

theorem split_context (F : Fin n → Z × (Fin m → A) → X → ℝ) :
    avg (context (uniform (Fin n)) τ p m)
      (fun z => F z.2.1 (old z.1 z.2.1,z.2.2) (x z.1 z.2.1)) =
    avg (uniform (Fin n)) (fun i =>
      avg (Bipartite.sample q p (Fin m)) (fun z => avg μ (F i z))) := by
  simp only [context,Bipartite.sample,avg_joint]
  rw [Probe.swap]
  apply congrArg (avg _)
  funext i
  have h := congrArg (fun a : Probe.Law (Z × X) =>
    avg a (fun z => avg (iid p (Fin m)) (fun l => F i (z.1,l) z.2))) (split i)
  simp only [avg_push,avg_joint] at h
  refine h.trans ?_
  apply congrArg (avg q)
  funext z
  exact Probe.swap μ (iid p (Fin m)) (fun y v => F i (z,v) y)

theorem bad_context (P : Z × (Fin m → A) → Prop) :
    bad (context (uniform (Fin n)) τ p m) (prefixTest old P) =
      bad (Bipartite.sample q p (Fin m)) P := by
  rw [bad_avg,bad_avg]
  have h := split_context τ q μ p old x split (fun _ z _ => if P z then 0 else 1)
  simp only [avg_const] at h
  refine Eq.trans ?_ h
  apply congrArg (avg _)
  funext z
  by_cases e : P (old z.1 z.2.1,z.2.2) <;> simp [prefixTest,e]

theorem after_context (P : Z × (Fin m → A) → Prop)
    (hp : bad (Bipartite.sample q p (Fin m)) P < 1)
    (F : Fin n → Z × (Fin m → A) → X → ℝ) :
    avg (after (context (uniform (Fin n)) τ p m) (keep (prefixTest old P)))
      (fun z => F z.2.1 (old z.1 z.2.1,z.2.2) (x z.1 z.2.1)) =
    avg (uniform (Fin n)) (fun i =>
      avg (after (Bipartite.sample q p (Fin m)) (keep P)) (fun z => avg μ (F i z))) := by
  let Q := Bipartite.sample q p (Fin m)
  have hmass : prob (context (uniform (Fin n)) τ p m) (keep (prefixTest old P)) =
      prob Q (keep P) := (sub_right_injective (b:=(1:ℝ))) (bad_context τ q μ p old x split P)
  have hpos : 0 < prob Q (keep P) := by change 1-prob Q (keep P) < 1 at hp; linarith
  apply mul_left_cancel₀ hpos.ne'
  conv_lhs => lhs; rw [← hmass]
  rw [bayes,← Probe.scale]
  have h := split_context τ q μ p old x split
    (fun i z y => (keep P).bit z * F i z y)
  refine h.trans ?_
  apply congrArg (avg _)
  funext i
  rw [bayes]
  simp only [Q,Probe.scale]

omit split

namespace Graph

variable {Y I B S T : Type}

def display (e : S ≃ T) (f : Y → I → Bool) (v : Y × Graph S) : Record T I :=
  Sum.elim (fun z => decide (v.2 (e.symm z.1) (e.symm z.2))) (f v.1)

theorem display_injective (e : S ≃ T) (f : Y → I → Bool) (hf : Function.Injective f) :
    Function.Injective (display e f) := by
  intro u v h
  apply Prod.ext
  · exact hf (funext (fun i => congrFun h (Sum.inr i)))
  · funext a b
    have he := congrFun h (Sum.inl (e a,e b))
    simpa [display] using he

end Graph

namespace Pairing

variable {S T B Y I : Type} [Fintype S] [Fintype B]
  {rev : A → A} {w : S → A} {v : T → A}
  (P : Pairing rev w) (g : B → A)

def growing (F : Graph (S ⊕ B) → ℝ) :=
  if _h : Nonempty (Attachment P g) then
    avg (uniform (Attachment P g)) fun d => F (Graph.grow P.adj d.old)
  else 0

omit [Fintype A] in
theorem growing_eq (F : Graph (S ⊕ B) → ℝ) [Nonempty (Attachment P g)] :
    P.growing g F = avg (uniform (Attachment P g)) (fun d => F (Graph.grow P.adj d.old)) := by
  unfold growing
  split
  · rfl
  · contradiction

omit [Fintype A] in
theorem display_avg (e : (S ⊕ B) ≃ T) (hw : ∀ u, v (e u) = Sum.elim w g u)
    (hr : Function.Involutive rev) (f : Y → I → Bool) (y : Y) (F : Record T I → ℝ) :
    Fresh.assign g e hw hr (f y) P F =
      P.growing g (fun G => F (Graph.display e f (y,G))) := by
  unfold Fresh.assign growing
  split
  · apply congrArg (avg _)
    funext d
    rw [grow_eq P hr]
    rfl
  · rfl

end Pairing

end Response.SATGraph
