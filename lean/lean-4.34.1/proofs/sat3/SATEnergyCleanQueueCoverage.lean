module

public import SATEnergySocketQueueFuel
@[expose] public section

/-!
# A nonaborted finite replay actually reads the whole requested physical window

The root source list is data in the original queue; subsequent entries
are determined by the actual mate and the real ordered owned-port list.
A clean replay that drains its queue includes every ordered query in the
physical radius viewed from any scheduled socket. Merely draining,
which is also possible on a hole or repeat, does not suffice.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.SocketQueue

variable {S V : Type} (owner : S → V) (ports : V → List S) (mate : S → S)

inductive CleanReplay : SocketQueue S V → List (S × S) → SocketQueue S V → Prop
  | nil (q) : CleanReplay q [] q
  | idle {q q' : SocketQueue S V} (h : q.todo=[]) (e : S × S) {tr : List (S × S)}
      (later : CleanReplay (stopped owner q e.1 e.2) tr q') : CleanReplay q (e::tr) q'
  | read {q' : SocketQueue S V} {tail : List (S × ℕ)} {seen : Finset V}
      {x : S} {d : ℕ} {tr : List (S × S)} (fresh : owner (mate x)∉seen)
      (later : CleanReplay (appendFresh owner ports ⟨tail,seen⟩ (mate x) d) tr q') :
      CleanReplay ⟨(x,d)::tail,seen⟩ ((x,mate x)::tr) q'

def portCovered (tr : List (S×S)) : ℕ → S → Prop
  | 0, x => (x,mate x)∈tr
  | n+1,x => (x,mate x)∈tr ∧ ∀ p∈ports (owner (mate x)), p≠mate x → portCovered tr n p

theorem portCovered_prepend (e : S×S) (tr : List (S×S)) (n : ℕ) (x : S)
    (h : portCovered owner ports mate tr n x) : portCovered owner ports mate (e::tr) n x := by
  induction n generalizing x with
  | zero => exact List.mem_cons_of_mem _ h
  | succ n ih =>
    exact ⟨List.mem_cons_of_mem _ h.1,fun p hp hn => ih p (h.2 p hp hn)⟩

theorem cleanReplay_covers_of_empty {q q' : SocketQueue S V} {tr : List (S×S)}
    (walk : CleanReplay owner ports mate q tr q') (done : q'.todo=[]) :
    ∀ e∈q.todo,portCovered owner ports mate tr e.2 e.1 := by
  induction walk with
  | nil q =>
    intro e he
    rw [done] at he
    cases he
  | idle h a later ih =>
    intro e he
    rw [h] at he
    cases he
  | @read q' tail seen x d tr fresh later ih =>
    rintro ⟨y,j⟩ he
    change (y,j)∈(x,d)::tail at he
    rcases List.mem_cons.mp he with he | he
    · cases he
      cases d with
      | zero => exact List.mem_cons_self
      | succ d =>
        refine ⟨List.mem_cons_self,?_⟩
        intro p hp hn
        apply portCovered_prepend
        apply ih done (p,d)
        change (p,d)∈tail++children owner ports (mate x) (d+1)
        apply List.mem_append_right
        rw [children,ite_eq_right (Nat.succ_ne_zero d)]
        exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true_eq.mpr hn⟩,by simp⟩
    · apply portCovered_prepend
      exact ih done (y,j) (List.mem_append_left _ he)

#print axioms cleanReplay_covers_of_empty
end Response.SATModel.EnergyBridge.SocketQueue