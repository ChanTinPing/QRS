module

public import SATReverseActualPairedResample
public import SATReverseNamedSpineEval
@[expose] public section

/-! Identify the literal Hellinger bill with the actual physical
possibly-empty sum of one-leaf replacements. The same new-field law is
integrated for each summand; this does not replace all leaves at once. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Finset MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem literalHellingerPay_named (n : ℕ) (s : BareShape n) (v : ShapeLeaves n s→UnitInterval)
    (y : UnitInterval) :
    literalHellingerPay n y (fixedWindow n s v) =
      ∑ l,ENNReal.ofReal (bernRootSq (windowField n (fixedWindow n s v)).val
        (windowField n (fixedWindow n s (Function.update v l y))).val) := by
  unfold literalHellingerPay
  rw [actual_literal_read_named]
  apply Finset.sum_congr rfl
  intro l _
  change ENNReal.ofReal (bernRootSq (spineOut n (v l) (namedNearestSpine n s v l)).val
    (spineOut n y (namedNearestSpine n s v l)).val) = _
  rw [actual_named_spineOut n s v l (v l),actual_named_spineOut n s v l y]
  have hv : Function.update v l (v l)=v := by
    funext i
    by_cases h : i=l
    · subst i; rw [Function.update_self]
    · rw [Function.update_of_ne h]
  rw [hv]

#print axioms literalHellingerPay_named
end Response.SATModel.ReverseReport

