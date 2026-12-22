module

public import CriticalQueryTrueResidualForestRatio
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]

/-- Pointwise product expansion with no dependence on the number of
factors except through their total absolute deviations. Used on the
local subtree normalization, not multiplied along a long branch. -/
theorem forest_product_taylor_abs (s : Finset I) (u : I→ℝ) :
    |(∏ i∈s,(1+u i))-1-(∑ i∈s,u i)|≤Real.exp (∑ i∈s,|u i|)*(∑ i∈s,|u i|)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha IH =>
    let z := ∑ i∈s,|u i|
    let t := |u a|
    let p := ∏ i∈s,(1+u i)
    let S := ∑ i∈s,u i
    let e := p-1-S
    have ht : 0≤t := abs_nonneg _
    have hz : 0≤z := sum_nonneg (fun _ _=>abs_nonneg _)
    have IH' : |e|≤Real.exp z*z^2 := IH
    have hEq : (1+u a)*p-1-(u a+S)=(1+u a)*e+u a*S := by unfold e; ring
    rw [prod_insert ha,sum_insert ha,sum_insert ha]
    change |(1+u a)*p-1-(u a+S)|≤Real.exp (t+z)*(t+z)^2
    rw [hEq]
    calc
      _ ≤ |(1+u a)*e|+|u a*S| := abs_add_le _ _
      _ = |1+u a| * |e|+t*|S| := by rw [abs_mul,abs_mul]
      _ ≤ (1+t)*(Real.exp z*z^2)+t*z := by
        apply add_le_add
        · exact mul_le_mul (by simpa only [abs_one] using abs_add_le (1:ℝ) (u a))
            IH' (abs_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht
      _ ≤ Real.exp (t+z)*z^2+t*z := by
        refine add_le_add ?_ le_rfl
        have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_nonneg z)
        rw [←Real.exp_add,add_comm t 1] at H
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H (sq_nonneg z)
      _ ≤ Real.exp (t+z)*(t+z)^2 := by
        have hO : 1≤Real.exp (t+z) := Real.one_le_exp_iff.mpr (add_nonneg ht hz)
        have hT := mul_le_mul_of_nonneg_right hO (mul_nonneg ht hz)
        have hSq : z^2+t*z≤(t+z)^2 := by nlinarith only [sq_nonneg t,mul_nonneg ht hz]
        calc
          _ ≤ Real.exp (t+z)*z^2+Real.exp (t+z)*(t*z) := by
            simpa only [one_mul] using add_le_add le_rfl hT
          _ ≤ _ := by rw [←mul_add]; exact mul_le_mul_of_nonneg_left hSq (Real.exp_nonneg _)

end
end JSP960.CriticalQuery.FixedSample
