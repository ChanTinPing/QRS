module

public import Response.Regular.RepairMove
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V : Type} [DecidableEq W] [Fintype V] {src : W → V}
    {R : W → W → Prop} {U : Finset W} {q : W → W} {i j : W}

def retract (src : W → V) (q : W → W) (i j : W) (v : V) :=
  if v = src j then src i else if v = src (q j) then src (q i) else v

namespace Move
variable (m : Move src R U q i j)

include m

theorem unchanged {u : W} (hu : u ∈ U) (t : R u (q u)) :
    retract src q i j (src u) = src u := by
  simp [retract,(m.disjoint _ hu t).1,(m.disjoint _ hu t).2]

theorem projected {A : Finset W} (sub : A ⊆ U) {x y : V}
    (h : y ∈ region src R A (switched q i j) x) :
    retract src q i j y ∈ region src R A q (retract src q i j x) := by
  refine (mem_filter.mp h).2 (fun v =>
    retract src q i j v ∈ region src R A q (retract src q i j x)) (origin _ _ _ _ _) ?_
  intro a ha act reached
  have t : retract src q i j (src j) = retract src q i j (src i) := by
    rw [m.unchanged m.im m.active]
    simp [retract]
  have z : retract src q i j (src (q j)) = retract src q i j (src (q i)) := by
    rw [m.unchanged (m.stays _ m.im) m.other]
    simp [retract,m.away.symm]
  by_cases ai : a = i
  · rw [ai,m.left,t]; rwa [ai] at reached
  by_cases b : a = q i
  · rw [b,m.right,z]; rwa [b] at reached
  by_cases c : a = j
  · rw [c,m.left',← t]; rwa [c] at reached
  by_cases d : a = q j
  · rw [d,m.right',← z]; rwa [d] at reached
  rw [m.fixed ai b c d] at act ⊢
  rw [m.unchanged (sub ha) act] at reached
  rw [m.unchanged (m.stays _ (sub ha)) (by rw [m.turn]; exact m.rev _ (sub ha) act)]
  exact hop _ _ _ _ ha act reached

end Move
end Response.Regular.Repair
