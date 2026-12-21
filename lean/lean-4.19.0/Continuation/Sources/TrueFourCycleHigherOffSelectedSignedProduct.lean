module

public import TrueFourCycleHigherOffActualSelectedTraceSwap
public import TrueFourCycleHigherOffReplicaIdentity
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

def higherOffActiveDifference {I : Type*} (active : Finset I)
    (shared replica : I→ℝ) : ℝ := ∏ i∈active, (shared i-replica i)

theorem higher_off_actual_exchange_changes_sign {I : Type*} [DecidableEq I]
    (active : Finset I) (i : I) (hi : i∈active)
    (x y x' y' : I→ℝ)
    (hChosen : x' i=y i ∧ y' i=x i)
    (hOther : ∀ j∈active,j≠i → x' j=x j ∧ y' j=y j) :
    higherOffActiveDifference active x' y'=-higherOffActiveDifference active x y := by
  unfold higherOffActiveDifference
  rw [←Finset.prod_erase_mul _ _ hi,←Finset.prod_erase_mul _ _ hi,hChosen.1,hChosen.2]
  have hKeep : ∏ j∈active.erase i, (x' j-y' j) = ∏ j∈active.erase i, (x j-y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hh,hj'⟩ := Finset.mem_erase.mp hj
    rw [(hOther j hj' hh).1,(hOther j hj' hh).2]
  rw [hKeep]
  ring

#print axioms higher_off_actual_exchange_changes_sign
end
end JSP960.TrueFourCycle
