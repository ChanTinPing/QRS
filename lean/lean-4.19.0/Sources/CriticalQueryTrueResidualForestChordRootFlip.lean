module

public import CriticalQueryTrueResidualForestChordReroot
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample

abbrev ForestTop (c : ForestShape) : ForestShape := .cons c .nil

/-- Reverse the edge to the first child, attaching original sibling branches
to the original root, and leaving the new root's branches in place. -/
def forest_root_flip_map (a b : ForestShape) :
    ForestPosition (ForestTop (.cons a b)) → ForestPosition (ForestTop (.cons b a))
  | .inl _ => .inr (.inl (.inl ()))
  | .inr (.inl (.inl _)) => .inl ()
  | .inr (.inl (.inr (.inl j))) => .inr (.inl (.inr (.inr j)))
  | .inr (.inl (.inr (.inr j))) => .inr (.inl (.inr (.inl j)))
  | .inr (.inr j) => nomatch j

theorem forest_root_flip_involutive (a b : ForestShape)
    (x : ForestPosition (ForestTop (.cons a b))) :
    forest_root_flip_map b a (forest_root_flip_map a b x)=x := by
  rcases x with ⟨⟩|((⟨⟩|(i|i))|i)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact nomatch i

def forest_root_flip (a b : ForestShape) :
    ForestPosition (ForestTop (.cons a b)) ≃ ForestPosition (ForestTop (.cons b a)) where
  toFun := forest_root_flip_map a b
  invFun := forest_root_flip_map b a
  left_inv := forest_root_flip_involutive a b
  right_inv := forest_root_flip_involutive b a

theorem forest_root_flip_adj (a b : ForestShape)
    (x y : ForestPosition (ForestTop (.cons a b))) :
    forestPosAdj (ForestTop (.cons a b)) x y ↔
    forestPosAdj (ForestTop (.cons b a)) (forest_root_flip a b x) (forest_root_flip a b y) := by
  rcases x with ⟨⟩|((⟨⟩|(x|x))|x)
  all_goals
    rcases y with ⟨⟩|((⟨⟩|(y|y))|y)
    all_goals first | rfl | exact Empty.elim y | exact Empty.elim x

end JSP960.CriticalQuery.FixedSample
