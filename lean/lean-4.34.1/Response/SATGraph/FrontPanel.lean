module

public import Response.SATGraph.TrialRecord
public import Response.SATGraph.Panel
@[expose] public section

/-!
# Read the full empirical panel on the untyped graph

A single function of a public sheet and a posterior on whole words
gives all the rows.  Both experiments use precisely this function.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

theorem push_twice {X A I : Type} [Fintype A] [Fintype X] [Fintype I]
    (q : Probe.Law X) (f : X → I) (g : I → A) :
    push (push q f) g = push q (fun x => g (f x)) := by
  apply law_ext
  intro u
  simp only [avg_push]


namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] [NeZero H] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d)
    [Fintype Γ] [Nonempty Γ] [Nonempty A] (loc : Fin n ↪ Γ)

variable [NeZero n]

def colorAt (M : Garden A X D b) (c : Bool) (p : Slot n b) (v : Fin n → X) :=
  (M.tip (p.2,c) (v p.1)).2

def front (M : Garden A X D b) (G : Graph (Ports n b))
    (q : Probe.Law (Fin n → X)) : Panel A where
  I := Slot n b
  pool := lottery G
  rows c p := push q (M.colorAt c p)

def back (y : (stage B).Row) (u : Probe.Law ((stage B).Inside y)) :=
  Panel.common (uniform (Fin H)) ((stage B).empirical y u)

omit [Fintype D] [NeZero H] [Nonempty A] in
theorem front_near (M : Garden A X D b) (G : Graph (Ports n b))
    (p q : Probe.Law (Fin n → X)) :
    (M.front G p).Near (M.front G q) (∑ x, |p.w x - q.w x|) := by
  apply Panel.near_rows
  intro c
  exact (Probe.mono _ (g := fun _ => ∑ x, |p.w x - q.w x|)
    (fun i => push_cost p q (M.colorAt c i))).trans (avg_const _ _).le

omit [NeZero n] [Nonempty A] [NeZero H] in
theorem color_letter (y : (stage B).Row) (w : (stage B).Inside y) (c : Bool) (i : Fin H) :
    M.colorAt c (role B c y i) ((stage B).raw w.val) =
      ((stage B).letters y w (site y.val.2 ((stage B).numbering y) c i)).2 := by
  let u := ((stage B).numbering y c i).val
  have hs : side u = c := ((stage B).numbering y c i).property.1
  unfold colorAt role
  rw [tip_eq]
  change (if c then M.right ((stage B).raw w.val (location u).1) (location u).2
    else M.left ((stage B).raw w.val (location u).1) (location u).2) =
    (col (book M.left ((stage B).raw w.val)) (book M.right ((stage B).raw w.val)) u).2
  rw [← hs]
  cases u <;> rfl

omit [NeZero n] [Nonempty A] [NeZero H] in
theorem color_row (y : (stage B).Row) (u : Probe.Law ((stage B).Inside y)) (c : Bool) (i : Fin H) :
    push (push u (fun w => (stage B).raw w.val)) (M.colorAt c (role B c y i)) =
      (stage B).empirical y u c i := by
  rw [push_twice,Stage.empirical]
  exact congrArg (push u) (funext fun w => color_letter B y w c i)

omit [Nonempty A] in
theorem live_panel (y : (stage B).Row) (u : Probe.Law ((stage B).Inside y)) :
    (M.front y.val.2 (push u (fun w => (stage B).raw w.val))).Near (back B y u) 0 := by
  intro c f C _ _ _
  change |avg (lottery y.val.2 c) (fun p =>
    f (push (push u (fun w => (stage B).raw w.val)) (M.colorAt c p))) -
      avg (uniform (Fin H)) (fun i => f ((stage B).empirical y u c i))| ≤ C*0
  rw [lottery_number _ _ ((stage B).numbering y c)]
  change |avg (uniform (Fin H)) (fun i =>
    f (push (push u (fun w => (stage B).raw w.val)) (M.colorAt c (role B c y i)))) - _| ≤ _
  simp only [color_row,sub_self,abs_zero,mul_zero,le_refl]


end Slate.Garden
end Response.SATGraph
