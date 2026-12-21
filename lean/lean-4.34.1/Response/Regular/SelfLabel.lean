module

public import Response.Regular.SelfRegion
@[expose] public section

open Finset Response.ER.Warning Response.ER.Warning.Net
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V : Type} [Fintype V] (src : W → V) (R : W → W → Prop)
    (U : Finset W) (q : W → W)

def label (x : V) := Classical.choose (show ∃ y, region src R U q y = region src R U q x from ⟨x,rfl⟩)

theorem label_eq (x y : V) :
    label src R U q x = label src R U q y ↔
      region src R U q x = region src R U q y := by
  have t (v) : region src R U q (label src R U q v) = region src R U q v :=
    Classical.choose_spec (show ∃ z, region src R U q z = region src R U q v from ⟨v,rfl⟩)
  constructor
  · intro h
    exact (t x).symm.trans ((congrArg (region src R U q) h).trans (t y))
  · intro h
    unfold label
    congr 1
    funext z
    rw [h]

theorem label_sub (x : V) :
    block (label src R U q) x ⊆ region src R U q x := by
  intro y hy
  rw [← (label_eq src R U q y x).mp (mem_filter.mp hy).2]
  exact origin _ _ _ _ _

theorem along (turn : Function.Involutive q) {i : W} (h : i ∈ U) (t : q i ∈ U)
    (a : R i (q i)) (b : R (q i) i) :
    label src R U q (src i) = label src R U q (src (q i)) := by
  apply (label_eq _ _ _ _ _ _).mpr
  apply Subset.antisymm
  · apply region_sub
    have e := hop src R U q t (by rw [turn]; exact b) (origin _ _ _ _ _)
    rwa [turn] at e
  · exact region_sub _ _ _ _ (hop _ _ _ _ h a (origin _ _ _ _ _))

end Response.Regular.SelfClass
