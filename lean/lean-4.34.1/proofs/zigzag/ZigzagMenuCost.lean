module

public import ZigzagProfileUniform
public import ZigzagMenuPositive
@[expose] public section

/-! Substituting the actual integer top count and the smaller graph
changes the quadratic penalty by less than the fluctuation scale. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Residue FibreRepair
variable {n a b x k : ℕ} {e M m r j Q : ℝ}

theorem offset_upper (he : 0 ≤ e) (he' : e ≤ 1) (hm : 0 ≤ M) :
    e*M - (1-exp (-e))*(M+e*M) ≤ -(e^2*M)/2 + 3*e^3*M := by
  have ht := Real.exp_bound (x:=-e) (n:=3) (by rw [abs_neg,abs_of_nonneg he];exact he') (by norm_num)
  norm_num [sum_range_succ,abs_of_nonneg he] at ht
  have hx : exp (-e) ≤ 1-e+e^2/2+e^3 := by
    linarith only [(abs_le.mp ht).2,show 0 ≤ e^3 by positivity]
  linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ M+e*M by positivity),
    mul_le_mul_of_nonneg_right he' (show 0 ≤ e^3*M by positivity),show 0 ≤ e^3*M by positivity]

theorem square_shift (hM : 0 < M) (hm : M/2 ≤ m) (hm' : m ≤ M)
    (hr : M-m ≤ r*M) (hp : 0 < e) (hj : 0 ≤ j)
    (hQ : |j-e*M| ≤ Q) (hq : Q ≤ e*M) :
    |j^2/m - e^2*M| ≤ 6*e*Q + 2*e^2*M*r := by
  have hq' : 0 ≤ Q := (abs_nonneg _).trans hQ
  have hm0 : 0 < m := by linarith
  have ht : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ r*M) hM
  have h : |j^2-(e*M)^2| ≤ Q*(3*e*M) := by
    rw [mul_comm Q]
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ j+e*M by positivity)]
    exact mul_le_mul (by linarith only [(abs_le.mp hQ).2,hq]) hQ (by positivity) (by positivity)
  have hd : |j^2-e^2*M*m| ≤ Q*(3*e*M)+e^2*M*(r*M) := by
    rw [show j^2-e^2*M*m = j^2-(e*M)^2 + e^2*M*(M-m) by ring]
    refine (abs_add_le _ _).trans (add_le_add h ?_)
    rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm'))]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  rw [show j^2/m-e^2*M = (j^2-e^2*M*m)/m by field_simp,abs_div,abs_of_pos hm0,div_le_iff₀ hm0]
  exact hd.trans (by linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 6*e*Q+2*e^2*M*r by positivity)])

#print axioms offset_upper
#print axioms square_shift
end Response.Zigzag.Replica.MenuAnchor
