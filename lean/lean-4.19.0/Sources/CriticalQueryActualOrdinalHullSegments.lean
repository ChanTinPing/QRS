module

public import CriticalQueryReducedAncestryOrdinal
public import CriticalQueryHullRoleBudget
@[expose] public section

/-! The reduced segments are now constructed for the actual ordinal
FIFO, beginning at the minimal ancestor hull of the desired marks. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def ordinalParentOnRoster (A : AbstractOrdinalFIFO)
    (i : Fin A.known) : Option (Fin A.known) :=
  match A.parent i.val with
  | none => none
  | some j => if hj : j < A.known then some ⟨j,hj⟩ else none

theorem ordinal_roster_parent_exact (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (i j : Fin A.known) :
    ordinalParentOnRoster A i=some j↔A.parent i.val=some j.val := by
  cases h : A.parent i.val with
  | none => simp [ordinalParentOnRoster,h]
  | some k =>
    have hk : k<A.known := (hA.2 _ _ h).trans i.isLt
    simp only [ordinalParentOnRoster,h,dite_eq_left hk,Option.some.injEq,Fin.ext_iff]

theorem ordinal_roster_parent_lower (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (i j : Fin A.known) (h : ordinalParentOnRoster A i=some j) : j.val < i.val :=
  hA.2 _ _ ((ordinal_roster_parent_exact A hA i j).mp h)

def actualOrdinalHull (A : AbstractOrdinalFIFO) (marks : Finset (Fin A.known)) :=
  ancestorHull (ordinalParentOnRoster A) A.known marks

def actualOrdinalHullParent (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (marks : Finset (Fin A.known)) :
    (↥(actualOrdinalHull A marks))→Option (↥(actualOrdinalHull A marks)) :=
  hullParent (ordinalParentOnRoster A) (actualOrdinalHull A marks)
    (fun x hx y hy=>ancestor_hull_parent_closed (ordinalParentOnRoster A) Fin.val
      (ordinal_roster_parent_lower A hA) A.known marks (fun i _=>i.isLt.le) x y hx hy)

def actualOrdinalHullSpecial (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (marks : Finset (Fin A.known)) : Finset ↥(actualOrdinalHull A marks) :=
  ancestryRoots (actualOrdinalHullParent A hA marks)∪
    ancestryBranches (actualOrdinalHullParent A hA marks)∪
    markedVerticesInHull (actualOrdinalHull A marks) marks

theorem actual_ordinal_hull_parent_agrees (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (marks : Finset (Fin A.known)) (x y : ↥(actualOrdinalHull A marks)) :
    actualOrdinalHullParent A hA marks x=some y↔A.parent x.val.val=some y.val.val :=
  (hull_parent_some_iff _ _ _ _ _).trans (ordinal_roster_parent_exact A hA x.val y.val)

theorem actual_ordinal_hull_special_card (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (marks : Finset (Fin A.known)) :
    (actualOrdinalHullSpecial A hA marks).card≤2*marks.card :=
  actual_ancestor_hull_special_role_budget (ordinalParentOnRoster A) Fin.val
    (ordinal_roster_parent_lower A hA) A.known marks (fun i _=>i.isLt.le)

theorem actual_ordinal_hull_non_special_unique_child (A : AbstractOrdinalFIFO) (hA : ordinalInvariant A)
    (marks : Finset (Fin A.known)) (x : ↥(actualOrdinalHull A marks))
    (hx : x∉actualOrdinalHullSpecial A hA marks) :
    ∃! y,actualOrdinalHullParent A hA marks y=some x := by
  apply exactly_one_nonbranch_ancestry_child
  · intro hLeaf
    have hh := ancestor_hull_no_unmarked_leaf (ordinalParentOnRoster A) Fin.val
      (ordinal_roster_parent_lower A hA) A.known marks (fun i _=>i.isLt.le) hLeaf
    exact hx (mem_union_right _ hh)
  · intro hBranch
    exact hx (mem_union_left _ (mem_union_right _ hBranch))

structure ActualHullSegment {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {marks : Finset (Fin A.known)} (tip : ↥(actualOrdinalHull A marks)) where
  firstParent : ↥(actualOrdinalHull A marks)
  anchor : ↥(actualOrdinalHull A marks)
  tail : List ↥(actualOrdinalHull A marks)
  tipSpecial : tip∈actualOrdinalHullSpecial A hA marks
  parent : actualOrdinalHullParent A hA marks tip=some firstParent
  path : UntilSpecial (actualOrdinalHullParent A hA marks)
    (fun x=>x∈actualOrdinalHullSpecial A hA marks) firstParent tail anchor

def actual_hull_reduced_segment {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {marks : Finset (Fin A.known)} (tip p : ↥(actualOrdinalHull A marks))
    (ht : tip∈actualOrdinalHullSpecial A hA marks)
    (hp : actualOrdinalHullParent A hA marks tip=some p) : ActualHullSegment (hA:=hA) tip := by
  let par := actualOrdinalHullParent A hA marks
  let spec := fun x=>x∈actualOrdinalHullSpecial A hA marks
  have hRank : ∀ x y,par x=some y→y.val.val < x.val.val := by
    intro x y hy
    exact hA.2 _ _ ((actual_ordinal_hull_parent_agrees _ _ _ _ _).mp hy)
  have hRoot : ∀ x,par x=none→spec x := by
    intro x hx
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩))
  let q := ascending_to_next_special par spec (fun x=>x.val.val) hRank hRoot A.known p p.val.isLt.le
  exact ⟨p,Classical.choose (Classical.choose_spec q),Classical.choose q,ht,hp,
    Classical.choose_spec (Classical.choose_spec q)⟩

def ActualHullSegment.ordinalList {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {marks : Finset (Fin A.known)} {tip : ↥(actualOrdinalHull A marks)}
    (s : ActualHullSegment (hA:=hA) tip) : List ℕ :=
  (tip::s.tail).map (fun w=>w.val.val)

theorem actual_hull_segment_is_parent_chain {A : AbstractOrdinalFIFO} {hA : ordinalInvariant A}
    {marks : Finset (Fin A.known)} {tip : ↥(actualOrdinalHull A marks)}
    (s : ActualHullSegment (hA:=hA) tip) :
    List.IsChain (fun x y=>A.parent x=some y) (ActualHullSegment.ordinalList (hA:=hA) s) := by
  unfold ActualHullSegment.ordinalList
  exact labelled_ancestry_segment_full A _ _ (fun w : ↥(actualOrdinalHull A marks)=>w.val.val)
    (fun x y h=>(actual_ordinal_hull_parent_agrees A hA marks x y).mp h)
    tip s.firstParent s.anchor s.tail s.path s.parent

#print axioms actual_hull_segment_is_parent_chain
#print axioms actual_ordinal_hull_special_card
end
end JSP960.CriticalQuery.FixedSample
