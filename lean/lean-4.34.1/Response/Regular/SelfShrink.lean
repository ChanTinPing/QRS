module

public import Response.Regular.SelfCycle
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V : Type} [DecidableEq W] [Fintype V] (src : W → V) (R : W → W → Prop)
    (U : Finset W) (q : W → W)

theorem shrink (turn : Function.Involutive q) (empty : cyclic src R U q = ∅)
    {i j : W} (hi : i ∈ U) (hj : j ∈ U) (ai : R i (q i)) (aj : R j (q j))
    (e : src (q i) = src j) (ne : j ≠ q i) :
    (branch src R U q j).card < (branch src R U q i).card := by
  have n (a) (ha : a ∈ U) (r : R a (q a)) :
      src a ∉ region src R (rest U a (q a)) q (src (q a)) := by
    intro h
    have d : a ∈ cyclic src R U q := mem_filter.mpr ⟨ha,by rw [branch,ite_eq_left r]; exact h⟩
    simp [empty] at d
  have dis := n j hj aj
  have diff : j ≠ i := by
    intro eq
    subst j
    apply dis
    rw [← e]
    exact origin _ _ _ _ _
  have t : i ∈ rest U j (q j) := mem_erase.mpr
    ⟨fun l => ne ((turn j).symm.trans (congrArg q l.symm)),mem_erase.mpr ⟨diff.symm,hi⟩⟩
  have z : j ∈ rest U i (q i) := mem_erase.mpr ⟨ne,mem_erase.mpr ⟨diff,hj⟩⟩
  rw [branch,branch,ite_eq_left ai,ite_eq_left aj]
  have oj : src j ∈ region src R (rest U i (q i)) q (src (q i)) :=
    by rw [← e]; exact origin _ _ _ _ _
  refine card_lt_card ⟨?_,fun sub => dis (sub oj)⟩
  intro v hv
  let A := region src R (rest U j (q j)) q (src (q j))
  let B := region src R (rest U i (q i)) q (src (q i))
  refine ((mem_filter.mp hv).2 (fun x => x ∈ A ∧ x ∈ B)
    ⟨origin _ _ _ _ _,hop _ _ _ _ z aj oj⟩ ?_).2
  intro a ha r u
  have s : a ≠ q i := by
    intro eq
    exact dis ((congrArg src (eq.trans rfl)).trans e ▸ u.1)
  have f : a ≠ i := by
    intro eq
    subst a
    exact dis (e ▸ hop src R _ q t ai u.1)
  exact ⟨hop _ _ _ _ ha r u.1,hop _ _ _ _
    (mem_erase.mpr ⟨s,mem_erase.mpr ⟨f,mem_of_mem_erase (mem_of_mem_erase ha)⟩⟩) r u.2⟩

end Response.Regular.SelfClass
