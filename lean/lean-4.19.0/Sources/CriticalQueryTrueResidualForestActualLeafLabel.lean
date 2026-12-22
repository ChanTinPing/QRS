module

public import CriticalQueryTrueResidualForestActualHasLeaf
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section

def forestLeafRootEquiv (c s : ForestShape) :
    Unit ⊕ ForestPosition (.cons c s) ≃ ForestPosition (.cons (.cons .nil c) s) where
  toFun
    | .inl _ => .inr (.inl (.inl ()))
    | .inr (.inl _) => .inl ()
    | .inr (.inr (.inl x)) => .inr (.inl (.inr (.inr x)))
    | .inr (.inr (.inr x)) => .inr (.inr x)
  invFun
    | .inl _ => .inr (.inl ())
    | .inr (.inl (.inl _)) => .inl ()
    | .inr (.inl (.inr (.inl e))) => nomatch e
    | .inr (.inl (.inr (.inr x))) => .inr (.inr (.inl x))
    | .inr (.inr x) => .inr (.inr (.inr x))
  left_inv x := by rcases x with ⟨⟩|(⟨⟩|(x|x)) <;> rfl
  right_inv x := by
    rcases x with ⟨⟩|((⟨⟩|(e|x))|x) <;> first | rfl | exact nomatch e

def forestLeafChildEquiv (c s c' : ForestShape)
    (e : Unit ⊕ ForestPosition c ≃ ForestPosition c') :
    Unit ⊕ ForestPosition (.cons c s) ≃ ForestPosition (.cons c' s) where
  toFun
    | .inl x => .inr (.inl (e (.inl x)))
    | .inr (.inl x) => .inl x
    | .inr (.inr (.inl x)) => .inr (.inl (e (.inr x)))
    | .inr (.inr (.inr x)) => .inr (.inr x)
  invFun
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => match e.symm x with
      | .inl y => .inl y
      | .inr y => .inr (.inr (.inl y))
    | .inr (.inr x) => .inr (.inr (.inr x))
  left_inv x := by
    rcases x with x|(x|(x|x))
    · change (match e.symm (e (.inl x)) with | .inl y => _ | .inr y => _) = _
      rw [e.symm_apply_apply]
    · rfl
    · change (match e.symm (e (.inr x)) with | .inl y => _ | .inr y => _) = _
      rw [e.symm_apply_apply]
    · rfl
  right_inv x := by
    rcases x with x|(x|x)
    · rfl
    · have he := e.apply_symm_apply x
      cases hz : e.symm x with
      | inl y =>
        rw [hz] at he
        simp only [hz,he]
        rfl
      | inr y =>
        rw [hz] at he
        simp only [hz,he]
        rfl
    · rfl

def forestLeafSiblingEquiv (c s s' : ForestShape)
    (e : Unit ⊕ ForestPosition s ≃ ForestPosition s') :
    Unit ⊕ ForestPosition (.cons c s) ≃ ForestPosition (.cons c s') where
  toFun
    | .inl x => .inr (.inr (e (.inl x)))
    | .inr (.inl x) => .inl x
    | .inr (.inr (.inl x)) => .inr (.inl x)
    | .inr (.inr (.inr x)) => .inr (.inr (e (.inr x)))
  invFun
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inr (.inr (.inl x))
    | .inr (.inr x) => match e.symm x with
      | .inl y => .inl y
      | .inr y => .inr (.inr (.inr y))
  left_inv x := by
    rcases x with x|(x|(x|x))
    · change (match e.symm (e (.inl x)) with | .inl y => _ | .inr y => _) = _
      rw [e.symm_apply_apply]
    · rfl
    · rfl
    · change (match e.symm (e (.inr x)) with | .inl y => _ | .inr y => _) = _
      rw [e.symm_apply_apply]
  right_inv x := by
    rcases x with x|(x|x)
    · rfl
    · rfl
    · have he := e.apply_symm_apply x
      cases hz : e.symm x <;> rw [hz] at he <;> simp only [hz,he] <;> rfl

end
end JSP960.CriticalQuery.Predictable

