module

public import BookPrivateCavitySameMStaticMultiRootOrientationBridge
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V J : Type*} [Fintype V] [Fintype J] [DecidableEq J]

def boolRowsEquiv : (Bool→V→Bool) ≃ ((V→Bool)×(V→Bool)) where
  toFun q := (q false,q true)
  invFun q := fun b=>if b then q.2 else q.1
  left_inv q := by funext b; cases b <;> rfl
  right_inv q := by cases q; rfl

noncomputable def pairColourOrientationEquiv (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (h₀ : colourPairAllowed A r₀ r₀ p)
    (comp : V→J) (rep : J→V)
    (hrep : ∀ i,comp (rep i)=i ∧ r₀ false (rep i)≠r₀ true (rep i))
    (hpath : ∀ x,r₀ false x≠r₀ true x → Relation.ReflTransGen
      (exclusiveEdge A (r₀ false) (r₀ true)) x (rep (comp x)))
    (hcomp : ∀ x y,A x y=true → r₀ false x≠r₀ true x → r₀ false y≠r₀ true y → comp x=comp y) :
    {s : J→Bool // colorChar (oddComponents (exclusiveRootCount comp (r₀ false) (r₀ true))
      (exclusiveRootCount comp (r₀ true) (r₀ false))) s=boolSign true }
      ≃ {q : Bool→V→Bool // colourPairAllowed A r₀ q p} := by
  have hWell : rowOK A (r₀ false) (r₀ true) := ((colourPairAllowed_to_orientation_fibre A r₀ r₀ p h₀).mp h₀).1.2
  let e := parityComponentOrientationEquiv A (r₀ false) (r₀ true) hWell comp rep hrep hpath hcomp 0 0 true
  refine e.trans ?_
  refine {
    toFun := fun t => ⟨boolRowsEquiv.symm t.1.1,?_⟩
    invFun := fun q => ⟨⟨boolRowsEquiv q.1,?_⟩,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · apply (colourPairAllowed_to_orientation_fibre A r₀ _ p h₀).mpr
    refine ⟨⟨t.1.2.2,t.1.2.1⟩,t.2⟩
  · exact ⟨((colourPairAllowed_to_orientation_fibre A r₀ _ p h₀).mp q.2).1.2,
      ((colourPairAllowed_to_orientation_fibre A r₀ _ p h₀).mp q.2).1.1⟩
  · exact ((colourPairAllowed_to_orientation_fibre A r₀ _ p h₀).mp q.2).2
  · intro t
    apply Subtype.ext
    apply Subtype.ext
    exact boolRowsEquiv.apply_symm_apply _
  · intro q
    apply Subtype.ext
    exact boolRowsEquiv.symm_apply_apply _

end JSP960.BookPrivateCavity.SameM
