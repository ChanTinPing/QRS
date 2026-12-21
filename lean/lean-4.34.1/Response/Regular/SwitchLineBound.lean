module

public import Response.Regular.SwitchLines
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ}

omit [Fintype C] [DecidableEq C] in
theorem rowScale_bound (hl : p ≤ 1/2) (a : Option C) :
    |(rowScale p a)⁻¹| ≤ 2 := by
  have h : 1/2 ≤ rowScale p a := by cases a <;> unfold rowScale <;> linarith
  have u : 0 < rowScale p a := by linarith
  rw [abs_inv,abs_of_pos u,inv_le_iff_one_le_mul₀ u]
  linarith

theorem switch_line_bound (hl : p ≤ 1/2) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C)
    (I J : Finset (Option C)) (hi : I ⊆ alternatives a.1) (hj : J ⊆ alternatives a.2) :
    let f := slotShift p T a
    let v := rowShift p T
    selectedLine I (deltaFlag f true false) ≤ 2*selectedLine I (v (none,a.2)) +
      selectedLine I (v a) ∧
    selectedColumn J (deltaFlag f false true) ≤ 2*selectedColumn J (v (a.1,none)) +
      selectedColumn J (v a) := by
  intro f v
  have hp : 1-p ≠ 0 := by linarith
  constructor
  · unfold selectedLine
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i h => ?_
    have e (j) : deltaFlag f true false (i,j) =
        (rowScale p a.1)⁻¹ * v (none,a.2) (i,j) - v a (i,j) := by
      unfold v
      rw [← show slotShift p T a (i,j) true false = _ from switch_left_line hp hq T a i j (hi h)]
      rfl
    simp_rw [e]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (rowScale_bound hl _) (abs_nonneg _)) le_rfl
  · unfold selectedColumn
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j h => ?_
    have e (i) : deltaFlag f false true (i,j) =
        (rowScale p a.2)⁻¹ * v (a.1,none) (i,j) - v a (i,j) := by
      unfold v
      rw [← show slotShift p T a (i,j) false true = _ from switch_right_line hp hq T a i j (hj h)]
      rfl
    simp_rw [e]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (rowScale_bound hl _) (abs_nonneg _)) le_rfl

end Response.Regular
