module

public import CriticalQueryTrueResidualForestActualSparseBill
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {Ω : Type*} [Fintype Ω]

/-- A convenient strict exponent vector for the late window:
size moment below r^1.7, local log-error below r^(-.9),
and the already averaged bad-switch mass tending to zero. -/
theorem forest_sparse_bill_power (r L : ℝ) (hr : 1≤r)
    (P : FiniteLaw Ω) (δ cubic bad : Ω→ℝ)
    (hL0 : 0≤L) (hL : L≤r^(-(9/10):ℝ))
    (hδ : mean P (fun w=>(δ w)^2)≤r^(-(6/5):ℝ))
    (hC0 : 0≤mean P cubic) (hC : mean P cubic≤r^(17/10:ℝ))
    (hB : mean P bad≤r^(-(1/10):ℝ)) :
    √(576*r*mean P (fun w=>(δ w)^2)+72*L^2*mean P cubic+6*mean P bad) ≤
      √(654*r^(-(1/10):ℝ)) := by
  have hr0 : 0≤r := zero_le_one.trans hr
  have hh : r^(-(1/5):ℝ)≤r^(-(1/10):ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have h1 : r*mean P (fun w=>(δ w)^2)≤r^(-(1/10):ℝ) := by
    refine (mul_le_mul_of_nonneg_left hδ hr0).trans ?_
    nth_rw 1 [←Real.rpow_one r]
    rw [←Real.rpow_add (by linarith : 0<r)]
    convert hh using 1
    norm_num
  have h2 : L^2*mean P cubic≤r^(-(1/10):ℝ) := by
    calc
      _ ≤ (r^(-(9/10):ℝ))^2*(r^(17/10:ℝ)) := by
        exact mul_le_mul (pow_le_pow_left₀ hL0 hL _) hC hC0 (sq_nonneg _)
      _ = _ := by
        rw [pow_two,←Real.rpow_add (by linarith : 0<r),←Real.rpow_add (by linarith : 0<r)]
        norm_num
  apply Real.sqrt_le_sqrt
  have h₁ := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤576)
  have h₂ := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤72)
  have h₃ := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤6)
  linarith only [h₁,h₂,h₃]

end
end JSP960.CriticalQuery.Predictable

