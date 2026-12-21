module

public import CriticalQueryAncestorHull
@[expose] public section

/-! Before the next special ancestral vertex, a nonbranching arm is
deterministic in the child direction. Two reduced segments with
different special tips therefore cannot share an interior. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {I : Type*}

inductive UntilSpecial (next : I→Option I) (special : I→Prop) : I→List I→I→Prop
  | stop : ∀ x,special x→UntilSpecial next special x [x] x
  | more : ∀ x y t z,¬special x→next x=some y→UntilSpecial next special y t z→
      UntilSpecial next special x (x::t) z

theorem until_special_unique (next : I→Option I) (special : I→Prop)
    (x y z : I) (s t : List I)
    (hy : UntilSpecial next special x s y)
    (hz : UntilSpecial next special x t z) : y=z ∧ s=t := by
  induction hy generalizing t z with
  | stop x hx =>
    cases hz with
    | stop => exact ⟨rfl,rfl⟩
    | more => contradiction
  | more x x' s y hx hc hTail ih =>
    cases hz with
    | stop x hz => exact False.elim (hx hz)
    | more =>
      rename_i z y' t hN hEdge hTailNext
      have h := Option.some.inj (hc.symm.trans hEdge)
      cases h
      obtain ⟨hY,hT⟩ := ih z t hTailNext
      exact ⟨hY,by rw [hT]⟩

theorem until_special_tail_at_seen (next : I→Option I) (special : I→Prop)
    (x y w : I) (s : List I)
    (h : UntilSpecial next special x s y) (hw : w∈s) :
    ∃ t,UntilSpecial next special w t y := by
  induction h with
  | stop x hx =>
    have hEq := List.mem_singleton.mp hw
    exact ⟨[w],by rw [hEq]; exact UntilSpecial.stop _ hx⟩
  | more x xp s y hx hEq hT ih =>
    rcases List.mem_cons.mp hw with hE|hW
    · exact ⟨x::s,by rw [hE]; exact UntilSpecial.more _ _ _ _ hx hEq hT⟩
    · exact ih hW

theorem reduced_distinct_tip_segments_disjoint (next : I→Option I) (special : I→Prop)
    (x x' y z : I) (s t : List I)
    (hy : UntilSpecial next special x s y) (hz : UntilSpecial next special x' t z)
    (hne : y≠z) : s.Disjoint t := by
  intro w hs ht
  obtain ⟨s',hs'⟩:=until_special_tail_at_seen next special x y w s hy hs
  obtain ⟨t',ht'⟩:=until_special_tail_at_seen next special x' z w t hz ht
  exact hne (until_special_unique next special w y z s' t' hs' ht').1

theorem exactly_one_nonbranch_ancestry_child {I : Type*} [Fintype I] [DecidableEq I]
    (parent : I→Option I) (v : I) (hL : v∉ancestryLeaves parent) (hB : v∉ancestryBranches parent) :
    ∃! u,parent u=some v := by
  have hn : ¬ancestryDegree parent v=0 := by
    intro hh
    exact hL (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hb : ¬2≤ancestryDegree parent v := by
    intro hh
    exact hB (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have H : ((univ : Finset I).filter (fun u=>parent u=some v)).card=1 := by
    change ancestryDegree parent v=1
    omega
  obtain ⟨u,hu⟩:=card_eq_one.mp H
  have hu' : u∈(univ : Finset I).filter (fun z=>parent z=some v) := by rw [hu]; exact mem_singleton_self u
  have hX : parent u=some v := (mem_filter.mp hu').2
  refine ⟨u,hX,?_⟩
  intro w hW
  have ha : w∈(univ : Finset I).filter (fun z=>parent z=some v) := mem_filter.mpr ⟨mem_univ _,hW⟩
  rw [hu] at ha
  exact mem_singleton.mp ha

#print axioms reduced_distinct_tip_segments_disjoint
#print axioms exactly_one_nonbranch_ancestry_child
end
end JSP960.CriticalQuery.Predictable

