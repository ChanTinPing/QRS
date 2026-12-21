module

public import TrueFourCycleIndependentOffRawAtomCleanPrice
public import TrueFourCycleIndependentOffShortActualSignedJoin
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Pay the actual retained coefficient mismatch before extending a
physical trunk. Only true compatible pairs appear in this sum. -/
theorem off_short_relative_native_debt {X : Type*} (A : Finset X)
    (actual leading mass : X→ℝ) (η C : ℝ)
    (hη : 0≤η) (hMass : (∑ x∈A,mass x)≤C)
    (hRel : ∀ x∈A, |actual x-leading x|≤η*mass x) :
    |(∑ x∈A,actual x)-(∑ x∈A,leading x)|≤η*C := by
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x∈A,|actual x-leading x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x∈A,η*mass x := Finset.sum_le_sum hRel
    _ = η*(∑ x∈A,mass x) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass hη

end
end JSP960.TrueFourCycle
