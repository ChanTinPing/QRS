module

-- Source-only: restore the two true heterogeneous common-field endpoint factors after grouping.
public import TrueFourCycleAdjacentOpenSignedFreeMass
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def adjacentOpenEndpointWeighted (u v : I→ℝ) (A : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j=>u i*A i j*v j

theorem adjacent_open_endpoint_weighted_sum (u v : I→ℝ) (A B : Matrix I I ℝ)
    {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (hu : ∀ i,|u i|≤p) (hv : ∀ j,|v j|≤q) :
    effectiveEntryAbsSum (adjacentOpenEndpointWeighted u v (A+B))≤
      (p*q)*(effectiveEntryAbsSum A+effectiveEntryAbsSum B) := by
  unfold adjacentOpenEndpointWeighted effectiveEntryAbsSum rowAbs
  simp only [mul_add,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_add, Matrix.add_apply]
  simp only [abs_mul]
  calc
    _ = (|u i| * |v j|) * |A i j + B i j| := by ring
    _ ≤ (p*q)*(|A i j|+|B i j|) := mul_le_mul
        (mul_le_mul (hu i) (hv j) (abs_nonneg _) hp)
        (abs_add_le _ _) (abs_nonneg _) (mul_nonneg hp hq)

theorem adjacent_open_endpoint_restored_decay
    (u v : I→ℝ) (A B : Matrix I I ℝ) {U P M₁ M₂ C₁ C₂ : ℝ}
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (hu : ∀ i,|u i|≤C₁*Real.exp (-U)) (hv : ∀ j,|v j|≤C₂*Real.exp (-U))
    (hA : effectiveEntryAbsSum A≤P*M₁*(4*Real.exp U))
    (hB : effectiveEntryAbsSum B≤P*M₂*Real.exp U) :
    effectiveEntryAbsSum (adjacentOpenEndpointWeighted u v (A+B))≤
      C₁*C₂*P*(4*M₁+M₂)*Real.exp (-U) := by
  have hh := adjacent_open_endpoint_weighted_sum u v A B
    (show 0≤C₁*Real.exp (-U) by positivity) (show 0≤C₂*Real.exp (-U) by positivity) hu hv
  refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)).trans_eq ?_)
  have hExp : Real.exp (-U)*Real.exp (-U)*Real.exp U=Real.exp (-U) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  calc
    _=C₁*C₂*P*(4*M₁+M₂)*(Real.exp (-U)*Real.exp (-U)*Real.exp U) := by ring
    _=_ := by rw [hExp]

#print axioms adjacent_open_endpoint_restored_decay
end
end JSP960.TrueFourCycle
