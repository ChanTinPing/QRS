module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! A bound for two alternating reveals on an edge. The edge measure has
mass d and the root measure has mass one. The spaces need not be complete. -/
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Response.ER.Branching
variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R]

theorem projection_bound {x y : E} (h : ⟪x,y⟫ = ‖y‖^2) : ‖y‖ ≤ ‖x‖ := by
  have := (le_abs_self _).trans (abs_real_inner_le_norm x y)
  nlinarith [norm_nonneg y,norm_nonneg x]

/-- A sum over sockets preserves the norm of the single-branch increments
when the cross terms vanish. -/
theorem socket_bound {f : R} {x p : E} (sum : E → R)
    (adj : ⟪f,sum p⟫ = ⟪x,p⟫)
    (orth : ‖sum p‖^2 = ‖p‖^2)
    (proj : ⟪x,p⟫ = ‖p‖^2) : ‖p‖ ≤ ‖f‖ := by
  have h : ‖sum p‖ = ‖p‖ := by nlinarith [norm_nonneg (sum p),norm_nonneg p]
  exact h ▸ projection_bound (adj.trans (proj.trans orth.symm))

theorem diagonal {I : Type*} [Fintype I] (x y : I → E)
    (h : ∀ i j, i ≠ j → ⟪x i,y j⟫ = 0) :
    ⟪∑ i, x i,∑ i, y i⟫ = ∑ i, ⟪x i,y i⟫ := by
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum,sum_eq_single i]
  · intro j _ hj
    exact h i j hj.symm
  simp

theorem project_sum {I : Type*} [Fintype I] (x : E) (p : I → E)
    (h : ∀ i j, i ≠ j → ⟪p i,p j⟫ = 0)
    (hp : ∀ i, ⟪x,p i⟫ = ‖p i‖^2) :
    ⟪x,∑ i, p i⟫ = ‖∑ i, p i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,diagonal p p h,inner_sum]
  simp only [hp,real_inner_self_eq_norm_sq]

theorem split_bound {x y p q : E} {a b c : ℝ}
    (hx : ‖x‖ ≤ c*a) (hy : ‖y‖ ≤ c*b)
    (hp : ‖p‖ ≤ a) (hq : ‖q‖ ≤ b)
    (h : ⟪x-p,y-q⟫ = 0) (he : ⟪x,p⟫ = ‖p‖^2) :
    |⟪x,y⟫| ≤ 2*c*a*b := by
  have hn : ‖x-p‖ ≤ ‖x‖ := by
    have hh := norm_sub_sq_real x p
    nlinarith [norm_nonneg x,norm_nonneg (x-p)]
  have ht : ⟪x,y⟫ = ⟪x-p,q⟫ + ⟪p,y⟫ := by
    rw [inner_sub_right] at h
    rw [← sub_eq_zero.mp h,inner_sub_left]
    ring
  rw [ht]
  apply (abs_add_le _ _).trans
  have h₁ := (abs_real_inner_le_norm (x-p) q).trans
    (mul_le_mul (hn.trans hx) hq (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h₂ := (abs_real_inner_le_norm p y).trans
    (mul_le_mul hp hy (norm_nonneg _) ((norm_nonneg _).trans hp))
  linarith
end Response.ER.Branching
