module

public import CriticalQueryTrueResidualForestChordSiblingSwap
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample

def forestPosDepth : (t : ForestShape)→ForestPosition t→ℕ
  | .nil, x => nomatch x
  | .cons _ _, .inl _ => 0
  | .cons c _, .inr (.inl j) => forestPosDepth c j + 1
  | .cons _ s, .inr (.inr j) => forestPosDepth s j

structure ForestRootChart (t s : ForestShape) where
  equiv : ForestPosition t ≃ ForestPosition s
  adj : ∀ x y,forestPosAdj t x y ↔ forestPosAdj s (equiv x) (equiv y)
  root : ∀ x,forestPosRoot t x ↔ forestPosRoot s (equiv x)
  depth : ∀ x,forestPosDepth t x = forestPosDepth s (equiv x)

def ForestRootChart.refl (t : ForestShape) : ForestRootChart t t where
  equiv := Equiv.refl _
  adj _ _ := Iff.rfl
  root _ := Iff.rfl
  depth _ := rfl

def ForestRootChart.trans {t s v : ForestShape} (E : ForestRootChart t s)
    (F : ForestRootChart s v) : ForestRootChart t v where
  equiv := E.equiv.trans F.equiv
  adj x y := (E.adj x y).trans (F.adj _ _)
  root x := (E.root x).trans (F.root _)
  depth x := (E.depth x).trans (F.depth _)

def ForestRootChart.cons {c c' s s' : ForestShape} (E : ForestRootChart c c')
    (F : ForestRootChart s s') : ForestRootChart (.cons c s) (.cons c' s') where
  equiv := Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr E.equiv F.equiv)
  adj := by
    rintro (u|(i|i)) (v|(j|j))
    · rfl
    · exact E.root j
    · rfl
    · exact E.root i
    · exact E.adj i j
    · rfl
    · rfl
    · rfl
    · exact F.adj i j
  root := by
    rintro (u|(i|i))
    · rfl
    · rfl
    · exact F.root i
  depth := by
    rintro (u|(i|i))
    · rfl
    · exact congrArg (·+1) (E.depth i)
    · exact F.depth i

def ForestRootChart.swap (a b c : ForestShape) :
    ForestRootChart (.cons a (.cons b c)) (.cons b (.cons a c)) where
  equiv := forest_sibling_swap a b c
  adj := forest_sibling_swap_adj a b c
  root := forest_sibling_swap_root a b c
  depth := by rintro (u|(x|(v|(x|x)))) <;> rfl

end JSP960.CriticalQuery.FixedSample
