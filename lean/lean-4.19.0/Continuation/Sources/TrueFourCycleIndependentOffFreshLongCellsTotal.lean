module

public import TrueFourCycleIndependentOffFreshActualCutWidthBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- All long native cells can be replaced simultaneously after they
are individually signed and paid. The remainder is measured against
the merged roster's unsigned weight. The leading sum is never
replaced by its absolute term-by-term mass. -/
theorem off_fresh_long_cells_total {I J : Type*}
    (K : Finset I) (R : I→Finset J) (C : I→J→ℝ)
    (sign w count : I→ℝ) (η γ U L : ℝ)
    (hη : 0≤η) (hγ : 0≤γ)
    (hSign : ∀ i∈K,|sign i|=1) (hW : ∀ i∈K,0≤w i)
    (hCount : ∀ i∈K, |((R i).card:ℝ)-count i|≤γ*count i)
    (hPrice : ∀ i∈K,∀ j∈R i,|C i j-sign i*w i|≤η*w i)
    (hMass : (∑ i∈K,w i*count i)≤U)
    (hLead : |∑ i∈K,sign i*w i*count i|≤L) :
    |∑ i∈K,∑ j∈R i,C i j|≤L+(γ+η*(1+γ))*U := by
  let A i := ∑ j∈R i,C i j
  let H i := sign i*w i*count i
  have hS : (∑ i∈K,A i)=(∑ i∈K,H i)+(∑ i∈K,(A i-H i)) := by
    rw [←sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hB (i) (hi : i∈K) : |A i-H i|≤w i*count i*(γ+η*(1+γ)) :=
    off_fresh_long_signed_payment (R i) (C i) (sign i) (w i) (count i) η γ
      (hSign i hi) (hW i hi) hη (hCount i hi) (hPrice i hi)
  change |∑ i∈K,A i|≤_
  rw [hS]
  refine (abs_add_le _ _).trans (add_le_add hLead ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hB).trans ?_)
  rw [←Finset.sum_mul,mul_comm _ U]
  exact mul_le_mul_of_nonneg_right hMass (by positivity)

#print axioms off_fresh_long_cells_total
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
