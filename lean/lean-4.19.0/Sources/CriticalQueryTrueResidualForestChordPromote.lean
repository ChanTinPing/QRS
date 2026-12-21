module

public import CriticalQueryTrueResidualForestChordRootChart
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample

def forestFirst (a b : ForestShape) :
    Unit ⊕ ForestPosition a → ForestPosition (.cons a b)
  | .inl _ => .inl ()
  | .inr x => .inr (.inl x)

/-- Promote the tree containing a distinguished position into the first
sibling slot. Neither adjacency nor root distance changes. -/
theorem forest_promote_containing_tree (t : ForestShape) (x : ForestPosition t) :
    ∃ a b, ∃ E : ForestRootChart t (.cons a b), ∃ q, E.equiv x=forestFirst a b q := by
  induction t with
  | nil => exact nomatch x
  | cons a b ha hb =>
    rcases x with u|(x|x)
    · exact ⟨a,b,.refl _,.inl (),rfl⟩
    · exact ⟨a,b,.refl _,.inr x,rfl⟩
    · obtain ⟨c,d,E,q,hq⟩ := hb x
      refine ⟨c,.cons a d,((ForestRootChart.refl a).cons E).trans (ForestRootChart.swap a c d),q,?_⟩
      change forest_sibling_swap a c d (Sum.inr (Sum.inr (E.equiv x)))=_
      rw [hq]
      rcases q with u|q <;> rfl

end JSP960.CriticalQuery.FixedSample
