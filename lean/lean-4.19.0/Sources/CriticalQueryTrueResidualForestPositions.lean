module

public import CriticalQueryTrueResidualForestInducedGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

def ForestPosition : ForestShape→Type
  | .nil => Empty
  | .cons c s => Unit ⊕ (ForestPosition c ⊕ ForestPosition s)

def forestPosLabel : (t : ForestShape)→ForestLabeling X t→ForestPosition t→X
  | .nil, _, p => nomatch p
  | .cons _ _, (x,_,_), Sum.inl _ => x
  | .cons c _, (_,a,_), Sum.inr (Sum.inl p) => forestPosLabel c a p
  | .cons _ s, (_,_,b), Sum.inr (Sum.inr p) => forestPosLabel s b p

def forestPosRoot : (t : ForestShape) → ForestPosition t → Prop
  | .nil, p => nomatch p
  | .cons _ _, Sum.inl _ => True
  | .cons _ _, Sum.inr (Sum.inl _) => False
  | .cons _ s, Sum.inr (Sum.inr p) => forestPosRoot s p

def forestPosAdj : (t : ForestShape) → ForestPosition t → ForestPosition t → Prop
  | .nil, p, _ => nomatch p
  | .cons _ _, Sum.inl _, Sum.inl _ => False
  | .cons c _, Sum.inl _, Sum.inr (Sum.inl q) => forestPosRoot c q
  | .cons c _, Sum.inr (Sum.inl q), Sum.inl _ => forestPosRoot c q
  | .cons c _, Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => forestPosAdj c p q
  | .cons _ s, Sum.inr (Sum.inr p), Sum.inr (Sum.inr q) => forestPosAdj s p q
  | .cons _ _, _, _ => False

theorem forest_position_occurs (t : ForestShape) (a : ForestLabeling X t) (p : ForestPosition t) :
    forestPosLabel t a p ∈ forestLabelUsed t a := by
  induction t with
  | nil => exact nomatch p
  | cons c s hc hs =>
    rcases a with ⟨x,a,b⟩
    rcases p with u|(p|p)
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (hc a p))
    · exact mem_insert_of_mem (mem_union_right _ (hs b p))

theorem forest_position_root_image (t : ForestShape) (a : ForestLabeling X t) (x : X) :
    x ∈ forestRootLabels t a ↔ ∃ p,forestPosRoot t p ∧ forestPosLabel t a p=x := by
  induction t with
  | nil =>
    constructor
    · simp [forestRootLabels]
    · rintro ⟨p,h⟩
      exact nomatch p
  | cons c s hc hs =>
    rcases a with ⟨y,a,b⟩
    constructor
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨Sum.inl (),trivial,rfl⟩
      · obtain ⟨p,hp,he⟩ := (hs b).mp hx
        exact ⟨Sum.inr (Sum.inr p),hp,he⟩
    · rintro ⟨p,hp,he⟩
      rcases p with u|(p|p)
      · have hh : y=x := he
        exact mem_insert.mpr (Or.inl hh.symm)
      · exact False.elim hp
      · exact mem_insert_of_mem ((hs b).mpr ⟨p,hp,he⟩)

omit [DecidableEq X] in
theorem forest_position_root_edge (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (a : ForestLabeling X t) (x : X)
    (ha : a ∈ forestLabelings H G t (some x))
    (p : ForestPosition t) (hp : forestPosRoot t p) :
    G.Adj x (forestPosLabel t a p) := by
  classical
  induction t with
  | nil => exact nomatch p
  | cons c s hc hs =>
    rcases a with ⟨y,a,b⟩
    obtain ⟨hy,hc,hs'⟩ := (forest_labelings_mem_cons H G c s (some x) y a b).mp ha
    rcases p with u|(p|p)
    · exact (mem_filter.mp hy).2
    · exact False.elim hp
    · exact hs b hs' p hp

end
end JSP960.CriticalQuery.FixedSample
