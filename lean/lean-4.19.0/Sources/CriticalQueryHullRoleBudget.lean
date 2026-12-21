module

public import CriticalQueryAncestorHull
@[expose] public section

/-! The support compression bound applied to the real closed hull,
without an assumed low count of branch or root vertices. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def markedVerticesInHull (H S : Finset I) : Finset ↥H :=
  univ.filter (fun x=>x.val∈S)

omit [Fintype I] in
theorem marked_hull_card (H S : Finset I) (hS : S⊆H) :
    (markedVerticesInHull H S).card=S.card := by
  let e : ↥H↪I := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (markedVerticesInHull H S).map e=S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a,ha,hab⟩:=mem_map.mp hx
      change a.val=x at hab
      rw [←hab]
      exact (mem_filter.mp ha).2
    · intro hx
      exact mem_map.mpr ⟨⟨x,hS hx⟩,by simp [markedVerticesInHull,hx],rfl⟩
  exact (card_map e).symm.trans (congrArg Finset.card he)

omit [Fintype I] in
theorem ancestor_hull_no_unmarked_leaf
    (parent : I→Option I) (rnk : I→ℕ)
    (hr : ∀ a b,parent a=some b→ rnk b<rnk a)
    (n : ℕ) (S : Finset I) (hn : ∀ x∈S,rnk x≤n) :
    let H := ancestorHull parent n S
    let p := hullParent parent H (fun x hx y=>ancestor_hull_parent_closed parent rnk hr n S hn x y hx)
    ancestryLeaves p⊆markedVerticesInHull H S := by
  classical
  dsimp only
  let H := ancestorHull parent n S
  let p := hullParent parent H (fun x hx y=>ancestor_hull_parent_closed parent rnk hr n S hn x y hx)
  intro v hL
  by_contra hh
  have hM : v.val∉S := fun hx=>hh (mem_filter.mpr ⟨mem_univ _,hx⟩)
  obtain ⟨w,hw,hp⟩:=ancestor_hull_unmarked_has_hull_child parent n S v.val v.property hM
  have ha : p ⟨w,hw⟩=some v := (hull_parent_some_iff parent H _ _ _).mpr hp
  have hb : 0<ancestryDegree p v := card_pos.mpr ⟨⟨w,hw⟩,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hc : ancestryDegree p v=0 := (mem_filter.mp hL).2
  omega

omit [Fintype I] in
theorem actual_ancestor_hull_special_role_budget
    (parent : I→Option I) (rnk : I→ℕ)
    (hr : ∀ a b,parent a=some b→ rnk b<rnk a)
    (n : ℕ) (S : Finset I) (hn : ∀ x∈S,rnk x≤n) :
    let H := ancestorHull parent n S
    let p := hullParent parent H (fun x hx y=>ancestor_hull_parent_closed parent rnk hr n S hn x y hx)
    ((ancestryRoots p∪ancestryBranches p)∪markedVerticesInHull H S).card≤2*S.card := by
  dsimp only
  let H := ancestorHull parent n S
  let p := hullParent parent H (fun x hx y=>ancestor_hull_parent_closed parent rnk hr n S hn x y hx)
  calc
    _≤2*(markedVerticesInHull H S).card :=
      reduced_ancestry_special_roles_card p _ (ancestor_hull_no_unmarked_leaf parent rnk hr n S hn)
    _=2*S.card := by rw [marked_hull_card _ _ (marked_in_ancestor_hull parent n S)]

#print axioms actual_ancestor_hull_special_role_budget
end
end JSP960.CriticalQuery.Predictable

