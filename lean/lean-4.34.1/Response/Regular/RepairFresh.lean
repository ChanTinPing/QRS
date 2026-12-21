module

public import Response.Regular.RepairLeaf
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V : Type} [DecidableEq W] [Fintype V] {src : W → V}
    {R : W → W → Prop} {U : Finset W} {q : W → W} {i j : W}

namespace Move
variable (m : Move src R U q i j)

include m

theorem leaves {u : W} (hu : u ∈ U) (t : R u (switched q i j u)) :
    (src u = src j → u = j) ∧ (src u = src (q j) → u = q j) := by
  by_cases a : u = i
  · rw [a]
    exact ⟨fun h => ((m.disjoint _ m.im m.active).1 h).elim,
      fun h => ((m.disjoint _ m.im m.active).2 h).elim⟩
  by_cases b : u = q i
  · rw [b]
    exact ⟨fun h => ((m.disjoint _ (m.stays _ m.im) m.other).1 h).elim,
      fun h => ((m.disjoint _ (m.stays _ m.im) m.other).2 h).elim⟩
  by_cases c : u = j
  · rw [c]; exact ⟨fun _ => rfl,fun h => (m.away h).elim⟩
  by_cases d : u = q j
  · rw [d]; exact ⟨fun h => (m.away h.symm).elim,fun _ => rfl⟩
  rw [m.fixed a b c d] at t
  exact ⟨fun h => ((m.disjoint u hu t).1 h).elim,fun h => ((m.disjoint u hu t).2 h).elim⟩

theorem unaffected (sym : ∀ a b, R a b → R b a) {u : W}
    (h : u ∈ cyclic src R U (switched q i j)) :
    u ≠ i ∧ u ≠ q i ∧ u ≠ j ∧ u ≠ q j := by
  have a := leaf (a:=j) m.turn' (fun _ => red m) sym
    (by rw [m.left']; exact (m.disjoint _ m.im m.active).1.symm)
    (fun _ hu t => (m.leaves hu t).1) h
  have b := leaf (a:=q j) m.turn' (fun _ => red m) sym
    (by rw [m.right']; exact (m.disjoint _ (m.stays _ m.im) m.other).2.symm)
    (fun _ hu t => (m.leaves hu t).2) h
  rw [m.left'] at a
  rw [m.right'] at b
  exact ⟨a.2,b.2,a.1,b.1⟩

end Move
end Response.Regular.Repair
