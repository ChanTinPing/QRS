module

public import Response.SATGraph.Stage
@[expose] public section

/-!
# Instantiate the posterior window on both sides of a bipartite trial

A fresh public mark is independent of the old state, but the conditional
law of its entire hidden word may be arbitrary. The ordering of the sides
in the word, unlike its letters, is prescribed in advance. Old-hole
indices are read off the visible graph.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

def truth {Z : Type} (f : Z → Bool) : Query Z :=
  ⟨fun z => if f z then 1 else 0,by intro z; split <;> simp,by intro z; split <;> simp⟩

namespace Bipartite
open Pairing

structure Batch (A X D : Type) [Fintype X] (h : ℕ) where
  μ : Probe.Law X
  tag : X → D
  word : X → Fin h → Bool × A
  schedule : Fin h → Bool
  times : ∀ u i, (word u i).1 = schedule i

variable {A Z X D Y L R J : Type} [Fintype A] [Fintype Z] [Fintype X] [Fintype D]
    [Fintype Y] [Fintype L] [Fintype R] {m h H b : ℕ}

abbrev Batch.Part (C : Batch A X D h) := Seen C.μ C.tag

abbrev Batch.New (C : Batch A X D h) (a : C.Part) := Cell C.μ C.tag a

namespace Stage

variable (B : Stage A Z Y L R m h H) (C : Batch A X D h)
    (layout : Fin b × Bool ≃ Fin h) (test : J → Z → Bool)

def extra (y : B.Row) (a : C.Part) :
    Printing (B.table y) flip (C.New a) (Graph ((L ⊕ R) ⊕ Fin h)) h where
  law := inCell C.μ C.tag a
  word u := C.word u.val
  row i := site y.val.2 (B.numbering y) (!C.schedule i)
  visible u i := by
    change site _ _ (!(C.word u.val i).1) = _
    rw [C.times]
  emit := Graph.grow y.val.2
  unique := Graph.grow_injective _

def pairUp (y : B.Row) :
    Printing (B.table y) flip (Fin b → A)
      (Graph (L ⊕ R) × (Fin b → pairSpace L R)) h where
  law := iid B.p (Fin b)
  word v := asks flip (request v) ∘ layout.symm
  row i := site y.val.2 (B.numbering y) (layout.symm i).2
  visible v i := by
    change site _ _ (flip (asks flip (request v) (layout.symm i))).1 = _
    generalize layout.symm i = j
    rcases j with ⟨j,d⟩
    rw [ask_label]
  emit := Graph.stitch layout y.val.2
  unique := Graph.stitch_injective _ _

def frame (y : B.Row) (a : C.Part) :
    Window (flip (A:=A)) (Fin H) (L ⊕ R) (Fin b)
      (B.Inside y) (C.New a) (Fin b → A) J h where
  base := inCell B.prior B.publicRow y
  word w := B.tags w.val
  pool w := B.state w.val
  graph := y.val.2
  common w := congrArg Prod.snd w.property
  table := B.table y
  shared := B.shared y
  query j := truth (fun w => test j (B.raw w.val))
  add := B.extra C y a
  repair := B.pairUp layout y
  layout := layout
  grows := rfl
  patches := rfl
  add_ok w _ := B.accepts w.val _
  repair_ok w _ := B.accepts w.val _

theorem frame_cover [Fintype J] [Nonempty J] [NeZero H]
    (u : (L ⊕ R) × (Bool × A) ↪ J)
    (hcheck : ∀ z s c, test (u (s,c)) z = decide (col (B.left z) (B.right z) s = c))
    (y : B.Row) (a : C.Part) (c : Bool × A) :
    let M := B.frame C layout test y a
    Covers (uniform J) M.query (uniform (Fin H))
      (fun i => M.table.tests M.word (i,c)) ((Fintype.card J:ℝ)/Fintype.card (Fin H)) := by
  let f := (B.table y).pick c
  let e : Fin H ↪ J := ⟨fun i => u (f i,c),fun _ _ h =>
    f.injective (congrArg Prod.fst (u.injective h))⟩
  apply covers_uniform e
  intro i
  have he : (fun w : B.Inside y => test (u (f i,c)) (B.raw w.val)) =
      (fun w => decide (B.tags w.val (f i) = c)) := by
    funext w
    exact hcheck _ _ _
  change truth (fun w : B.Inside y => test (u (f i,c)) (B.raw w.val)) = _
  rw [he]
  unfold truth Tables.tests Tables.colour
  congr 1
  funext w
  by_cases q : B.tags w.val (f i) = c <;> simp [frame,show (B.table y).pick c = f from rfl,q]

end Stage
end Bipartite
end Response.SATGraph
