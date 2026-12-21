module

public import Response.Regular.SupportTotal
public import Mathlib.Tactic.FieldSimp
@[expose] public section

open Finset Real
noncomputable section
namespace Response.Regular

theorem support_rate {A B k w N : ℝ} {d : ℕ} (ha : 0 < A) (hk : 0 < k) (hn : 0 ≤ N)
    (hw : 0 < w) (site : B*k^3 ≤ A)
    (edge : 2*w*d^2*N ≤ A*k*log k) (large : 32*exp 2*A^2 ≤ log k) :
    B * k * exp (1 + log k / 2) * (2 * w * d^2) * (exp 1 * N) ≤ 1/2 := by
  let L := log k / 4
  have l : 0 ≤ L := by unfold L; linarith only [large,show 0 < 32*exp 2*A^2 by positivity]
  have le : L ≤ exp L := by linarith only [add_one_le_exp L]
  have small : 8*exp 2*A^2 ≤ exp L := by unfold L at *; linarith only [large,le]
  have eq : exp (1 + log k / 2) * exp 1 = exp 2 * exp L ^ 2 := by
    rw [← exp_add,← exp_natCast_mul,← exp_add]
    congr 1
    unfold L
    push_cast
    ring
  have ke : k = exp L ^ 4 := by
    rw [← exp_natCast_mul]
    unfold L
    push_cast
    rw [show 4*(log k / 4) = log k by ring,exp_log hk]
  have p : 0 ≤ log k := by unfold L at l; linarith
  calc
    _ = B*k*(exp (1 + log k / 2)*exp 1)*(2*w*d^2*N) := by ring
    _ ≤ (A/k^3)*k*(exp 2*exp L^2)*(A*k*(4*exp L)) := by
      rw [eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr site) hk.le) (by positivity))
        (edge.trans (mul_le_mul_of_nonneg_left (by unfold L at *; linarith only [le])
          (by positivity))) (by positivity) (by positivity)
    _ = 4*exp 2*A^2/exp L := by rw [ke]; field_simp
    _ ≤ _ := (div_le_iff₀ (exp_pos L)).mpr (by linarith only [small])

end Response.Regular
