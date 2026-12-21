module

public import CriticalQueryTrueResidualForestChordRootFlip
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample

/-- Swap the first two attached branches, keeping each entire branch
and every subsequent sibling unchanged. -/
def forest_sibling_swap_map (a b c : ForestShape) :
    ForestPosition (.cons a (.cons b c)) → ForestPosition (.cons b (.cons a c))
  | .inl _ => .inr (.inr (.inl ()))
  | .inr (.inl x) => .inr (.inr (.inr (.inl x)))
  | .inr (.inr (.inl _)) => .inl ()
  | .inr (.inr (.inr (.inl x))) => .inr (.inl x)
  | .inr (.inr (.inr (.inr x))) => .inr (.inr (.inr (.inr x)))

theorem forest_sibling_swap_involutive (a b c : ForestShape)
    (x : ForestPosition (.cons a (.cons b c))) :
    forest_sibling_swap_map b a c (forest_sibling_swap_map a b c x)=x := by
  rcases x with ⟨⟩|(i|(⟨⟩|(i|i))) <;> rfl

def forest_sibling_swap (a b c : ForestShape) :
    ForestPosition (.cons a (.cons b c)) ≃ ForestPosition (.cons b (.cons a c)) where
  toFun := forest_sibling_swap_map a b c
  invFun := forest_sibling_swap_map b a c
  left_inv := forest_sibling_swap_involutive a b c
  right_inv := forest_sibling_swap_involutive b a c

theorem forest_sibling_swap_adj (a b c : ForestShape)
    (x y : ForestPosition (.cons a (.cons b c))) :
    forestPosAdj (.cons a (.cons b c)) x y ↔
    forestPosAdj (.cons b (.cons a c)) (forest_sibling_swap a b c x) (forest_sibling_swap a b c y) := by
  rcases x with ⟨⟩|(x|(⟨⟩|(x|x))) <;> rcases y with ⟨⟩|(y|(⟨⟩|(y|y))) <;> rfl

theorem forest_sibling_swap_root (a b c : ForestShape)
    (x : ForestPosition (.cons a (.cons b c))) :
    forestPosRoot (.cons a (.cons b c)) x ↔
    forestPosRoot (.cons b (.cons a c)) (forest_sibling_swap a b c x) := by
  rcases x with ⟨⟩|(x|(⟨⟩|(x|x))) <;> rfl

end JSP960.CriticalQuery.FixedSample
