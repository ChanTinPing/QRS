module

public import TrueFourCycleEffectiveSignedPrefixLeftFactor
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveOccupiedAbs (M X : Matrix I I ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * |X i j|

omit [DecidableEq I] in
theorem effective_occupied_abs_add_le (M X Y : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) :
    effectiveOccupiedAbs M (X+Y) ≤ effectiveOccupiedAbs M X+effectiveOccupiedAbs M Y := by
  unfold effectiveOccupiedAbs
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _=>?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _=>?_
  rw [←mul_add,Matrix.add_apply]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hM i j)

omit [DecidableEq I] in
theorem effective_occupied_two_arm_long_split (M L S H R T : Matrix I I ℝ)
    (hM : ∀ i j,0≤M i j) :
    effectiveOccupiedAbs M (L*H*R-S*H*T) ≤
      effectiveOccupiedAbs M ((L-S)*(H*R)) +
        effectiveOccupiedAbs M ((S*H)*(R-T)) := by
  have hEq : L*H*R-S*H*T=((L-S)*(H*R))+((S*H)*(R-T)) := by
    rw [sub_mul,mul_sub,←Matrix.mul_assoc L H R,←Matrix.mul_assoc S H R]
    abel
  rw [hEq]
  exact effective_occupied_abs_add_le _ _ _ hM

#print axioms effective_occupied_two_arm_long_split
end
end JSP960.TrueFourCycle

