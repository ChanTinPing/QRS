module

public import BookJointSurvivalBirthLog
public import TrueFourCycleBirthColour
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
noncomputable section

def ActualVertexParentClosed {m : ℕ} (L : BirthLog m) (U : Finset ℕ) : Prop :=
  ∀ x∈U,L.backSlots x⊆U

def IsActualExtraParentHull {m : ℕ} (L : BirthLog m) (e : Edge) (S : Finset ℕ) : Prop :=
  L.initial⊆S ∧ edgeEnds e⊆S ∧ ActualVertexParentClosed L S ∧
    ∀ U : Finset ℕ,L.initial⊆U→edgeEnds e⊆U→ActualVertexParentClosed L U→S⊆U

theorem actual_extra_parent_hull_unique {m : ℕ} (L : BirthLog m) (e : Edge) {S U : Finset ℕ}
    (hS : IsActualExtraParentHull L e S) (hU : IsActualExtraParentHull L e U) : S=U :=
  Finset.Subset.antisymm (hS.2.2.2 U hU.1 hU.2.1 hU.2.2.1)
    (hU.2.2.2 S hS.1 hS.2.1 hS.2.2.1)

end
end JSP960.TrueFourCycle
