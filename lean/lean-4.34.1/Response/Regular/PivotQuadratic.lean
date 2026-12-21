module

public import Response.Regular.PivotLeading
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {x y : ℝ}

theorem derivative (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z => cost z y) (log (x/y)) x := by
  have a := hasDerivAt_id' x
  have h := ((a.mul ((a.div_const y).log (by dsimp; positivity))).sub a).add_const y
  have eq : 1*log (x/y) + x*(1/y/(x/y)) - 1 = log (x/y) := by field_simp; ring
  exact eq ▸ h

theorem increase {f g : ℝ → ℝ} (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (pos : ∀ t, 0 < t → 0 ≤ g t) : MonotoneOn f (Set.Ioi 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => (hd t (interior_subset h)).hasDerivWithinAt)
    (fun t h => pos t (interior_subset h))

theorem increase_left (hy : 0 < y) :
    MonotoneOn (fun t => 2*t*cost t y - (t-y)^2) (Set.Ioi 0) := by
  refine increase (g:=fun t => 4*cost t y) ?_ (fun t ht =>
    mul_nonneg (by norm_num) (cost_nonneg ht.le hy))
  intro t ht
  have a := hasDerivAt_id' t
  have h := ((a.const_mul 2).mul (derivative ht hy)).sub ((a.sub_const y).pow 2)
  convert h using 1
  unfold cost
  push_cast
  ring

theorem increase_right (hy : 0 < y) :
    MonotoneOn (fun t => (t-y)^2 - 2*y*cost t y) (Set.Ioi 0) := by
  refine increase (g:=fun t => 2*cost y t) ?_ (fun t ht =>
    mul_nonneg (by norm_num) (cost_nonneg hy.le ht))
  intro t ht
  have a := hasDerivAt_id' t
  have h := ((a.sub_const y).pow 2).sub ((derivative ht hy).const_mul (2*y))
  convert h using 1
  rw [cost,log_div ht.ne' hy.ne',log_div hy.ne' ht.ne']
  push_cast
  ring

theorem quadratic (hx : 0 < x) (hy : 0 < y) :
    (x-y)^2/(2*max x y) ≤ cost x y ∧ cost x y ≤ (x-y)^2/(2*min x y) := by
  have z : cost y y = 0 := by simp [cost,div_self hy.ne']
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    constructor <;> linarith only [increase_left hy hx hy h,increase_right hy hx hy h,z,
      congrArg (fun u => 2*y*u) z]
  · rw [max_eq_left h,min_eq_right h,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    constructor <;> linarith only [increase_left hy hy hx h,increase_right hy hy hx h,z,
      congrArg (fun u => 2*y*u) z]

end Response.Regular.Pivot
