module

public import Response.Regular.Bonferroni
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
@[expose] public section

noncomputable section
namespace Response.Regular

theorem continuous_hit (r j : ℕ) : Continuous (fun p : ℝ => hit p r j) := by
  induction j generalizing r with
  | zero =>
    cases r <;> simp only [hit] <;> exact continuous_const
  | succ j ih =>
    cases r
    · simp only [hit]; exact continuous_const
    · simp only [hit]
      exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul (ih _)).add
        ((continuous_const.mul continuous_id).mul (ih _))

/-- Endpoint conditions stated using only three elementary powers.
l,h denote the endpoints for the common mass of each hard colour. -/
theorem root_bracket (r j : ℕ) {l h : ℝ} (lp : 0 < l) (order : l ≤ h) (cap : r*h ≤ 1)
    (lo : term₂ l r j ≤ (1-r*l)*(term₁ l r j-term₂ l r j))
    (hi : (1-r*h)*term₁ h r j ≤ term₂ h r j-2*term₃ h r j) :
    ∃ p ∈ Set.Icc l h, (1-r*p)*Z p r j = Y p r j := by
  let F := fun p : ℝ => (1-r*p)*Z p r j - Y p r j
  have ct : Continuous F := by
    have z : Continuous (fun p => Z p r j) := continuous_const.sub (continuous_hit r j)
    have y : Continuous (fun p => Y p r j) :=
      z.sub (continuous_const.mul ((continuous_hit (r-1) j).sub (continuous_hit r j)))
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul z).sub y
  have left := (mul_le_mul_of_nonneg_left order (Nat.cast_nonneg r)).trans cap
  have a : 0 ≤ F l := sub_nonneg.mpr (((Y_bounds lp.le r j left).2).trans
    (lo.trans (mul_le_mul_of_nonneg_left (Z_bounds lp.le r j left).1 (sub_nonneg.mpr left))))
  have hp := lp.le.trans order
  have b : F h ≤ 0 := sub_nonpos.mpr
    ((mul_le_mul_of_nonneg_left (Z_bounds hp r j cap).2 (sub_nonneg.mpr cap)).trans
      (hi.trans (Y_bounds hp r j cap).1))
  obtain ⟨p,m,e⟩ := intermediate_value_Icc' order ct.continuousOn (show 0 ∈ Set.Icc (F h) (F l) from ⟨b,a⟩)
  exact ⟨p,m,sub_eq_zero.mp e⟩

end Response.Regular
