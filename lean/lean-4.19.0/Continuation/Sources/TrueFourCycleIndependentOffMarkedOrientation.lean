module

public import TrueFourCycleIndependentOffMarkedBooleanSigns
public import TrueFourCycleIndependentOffTrueCurvShortLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Symmetry in ordered mark names is an exact mixed difference,
not a symmetry in their chronological first exposures. -/
theorem off_mark_mixed_swap (a : Bool→Bool→ℝ) :
    offMarkMixed (fun i j=>a j i)=offMarkMixed a := by
  unfold offMarkMixed
  ring

/-- Conversion of the derivative's one orientation to a complete
ordered roster. It is valid only for a swap-symmetric *whole* cell;
a single asymmetric arm-length cell need not be balanced. -/
theorem off_mark_complete_ordered_sum {X : Type*}
    (A : Finset X) (swap : X ≃ X) (f : X→ℝ)
    (hNo : Disjoint A (A.map swap.toEmbedding))
    (hSym : ∀ x∈A,f (swap x)=f x) :
    (∑ x∈A∪A.map swap.toEmbedding,f x)=2*(∑ x∈A,f x) := by
  rw [Finset.sum_union hNo,Finset.sum_map]
  have hEq : (∑ x∈A,f (swap.toEmbedding x))=∑ x∈A,f x := Finset.sum_congr rfl hSym
  rw [hEq]
  ring

end
end JSP960.TrueFourCycle
