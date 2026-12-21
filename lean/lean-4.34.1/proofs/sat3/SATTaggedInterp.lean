module

public import SATTaggedDifferences
public import Response.SATSign.FaceHighRelax
@[expose] public section

/-! The integral of two consecutive unnormalized cloud moments,
with no division by an intensity gap that may be zero. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set Real
open Response.SAT
open Response.ER (UnitInterval Law)

def bg (w : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  exp ((1-t)*w k+t*w (k+1))

def sec (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  exp (w k) * highBluePsi (w k-w (k+1))

theorem sec_diff (w : ℕ → ℝ) (k : ℕ) :
    sec w k * (w k-w (k+1)) = exp (w k)-exp (w (k+1)) := by
  unfold sec highBluePsi
  split_ifs with h
  · rw [sub_eq_zero.mp h]
    ring
  rw [mul_assoc,div_mul_cancel₀ _ h,mul_sub,mul_one,← exp_add]
  rw [show w k+ -(w k-w (k+1)) = w (k+1) by ring]

theorem sec_eq (w : ℕ → ℝ) (k : ℕ) :
    sec w k = ∫ t in (0:ℝ)..1, bg w t k := by
  unfold sec
  rw [highBluePsi_asIntegral,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [bg]
  rw [← exp_add]
  congr 1
  ring

theorem cont_bg (w : ℕ → ℝ) (n k : ℕ) :
    Continuous (fun t => diff 1 (bg w t) n k) := by
  induction n generalizing k with
  | zero => simp only [diff,bg]; fun_prop
  | succ n ih => exact (ih k).sub (continuous_const.mul (ih (k+1)))

theorem sec_moment (w : ℕ → ℝ) (n k : ℕ) :
    diff 1 (sec w) n k = ∫ t in (0:ℝ)..1, diff 1 (bg w t) n k := by
  induction n generalizing k with
  | zero => exact sec_eq w k
  | succ n ih =>
    simp only [diff,one_mul]
    rw [ih k,ih (k+1)]
    exact (intervalIntegral.integral_sub ((cont_bg w n k).intervalIntegrable _ _)
      ((cont_bg w n (k+1)).intervalIntegrable _ _)).symm

theorem sec_lift {w : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h1 : u * diff 1 (sec w) 1 0 ≤ diff 1 (sec w) 2 0)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, ∀ n : ℕ,
       u^n*(diff 1 (bg w t) 2 0-u*diff 1 (bg w t) 1 0) ≤
       diff 1 (bg w t) (n+2) 0-u*diff 1 (bg w t) (n+1) 0)
    (j : ℕ) : diff 1 (sec w) 1 0 * u^j ≤ diff 1 (sec w) (j+1) 0 := by
  refine diff_lift hu h1 ?_ j
  intro n
  have h (k : ℕ) : IntervalIntegrable (fun t => diff 1 (bg w t) k 0) volume 0 1 :=
    (cont_bg w _ _).intervalIntegrable _ _
  have H := intervalIntegral.integral_mono_on zero_le_one
    (((h 2).sub ((h 1).const_mul u)).const_mul (u^n))
    ((h (n+2)).sub ((h (n+1)).const_mul u)) (fun t ht' => ht t ht' n)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (h 2) ((h 1).const_mul u),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (h (n+2)) ((h (n+1)).const_mul u),
    intervalIntegral.integral_const_mul] at H
  simpa only [sec_moment] using H

#print axioms sec_lift
end Response.SATSign.Tagged
