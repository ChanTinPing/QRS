module

public import Response.SAT.Pay
public import Response.SAT.Tangent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection

theorem formF (x : ℝ) : F x * x = exp x - 1 := by
  have hd (t : ℝ) : HasDerivAt (fun t => exp (t*x)) (exp (t*x)*x) t := by
    simpa using ((hasDerivAt_id' t).mul_const x).exp
  have hi := (show Continuous (fun t => exp (t*x)*x) by fun_prop).intervalIntegrable
    (μ := volume) 0 1
  rw [F,← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp

theorem formG (x : ℝ) : G x * x = F x - 1 := by
  have hd (t : ℝ) :
      HasDerivAt (fun t => (1-t)*exp (t*x)) ((1-t)*exp (t*x)*x-exp (t*x)) t := by
    convert ((hasDerivAt_id' t).const_sub 1).mul (((hasDerivAt_id' t).mul_const x).exp) using 1
    ring
  have hi := (show Continuous (fun t => (1-t)*exp (t*x)*x) by fun_prop).intervalIntegrable
    (μ := volume) 0 1
  have hj := (show Continuous (fun t => exp (t*x)) by fun_prop).intervalIntegrable
    (μ := volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_mul_const] at he
  simp only [one_mul,sub_self,zero_mul,sub_zero,exp_zero] at he
  unfold G F
  linarith

theorem forms_zero : F 0 = 1 ∧ G 0 = 1/2 := by
  have hd (t : ℝ) : HasDerivAt (fun t => t-t^2/2) (1-t) t := by
    convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
    norm_num
  have hi := (show Continuous (fun t : ℝ => 1-t) by fun_prop).intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  simp only [F,G,mul_zero,exp_zero,mul_one,h]
  norm_num

def cleared (a b r θ η x : ℝ) :=
  (a*x^2+b*x*(exp x-1)-(exp x-1-x))*(θ+η*exp x)-r*(exp x-1)^2

theorem Price.of_cleared {a b r θ η : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (ht : 0 < θ) (he : 0 < η) (h0 : r / (θ+η) ≤ a+b-1/2)
    (h : ∀ x : ℝ, 0 ≤ cleared a b r θ η x) : Price a b r θ η := by
  refine ⟨ha,hr,ht,he,?_⟩
  intro x
  by_cases hx : x = 0
  · simpa [hx,forms_zero.1,forms_zero.2] using h0
  have hn := add_pos ht (mul_pos he (exp_pos x))
  rw [div_le_iff₀ hn]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hx)
  have hg : G x*x^2 = exp x-1-x := by
    rw [sq,← mul_assoc,formG,sub_mul,formF,one_mul]
  have hi := h x
  unfold cleared at hi
  rw [← hg,← formF] at hi
  linarith only [hi]
end Response.SAT.Reflection
