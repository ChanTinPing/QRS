module

public import Response.SAT.Modes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.SAT.Reflection

def F (x : ℝ) := ∫ t in (0:ℝ)..1, exp (t*x)
def G (x : ℝ) := ∫ t in (0:ℝ)..1, (1-t)*exp (t*x)
structure Price (a b r θ η : ℝ) : Prop where
  start : 0 ≤ a
  strict : 0 < r
  left : 0 < θ
  right : 0 < η
  bound : ∀ x : ℝ, r * F x ^ 2 / (θ+η*exp x) ≤ a+b*F x-G x

variable {a b r θ η : ℝ} {ι : Type}

theorem Price.quad (h : Price a b r θ η) (s x u v : ℝ) :
    G x*(u*u)+2*s*(F x*(u*v)) ≤ a*(u*u)+b*(F x*(u*u))+
      s^2/r*(θ*(v*v)+η*(exp x*(v*v))) := by
  have hr := h.strict
  have hz : 0 < θ+η*exp x := add_pos h.left (mul_pos h.right (exp_pos x))
  have hi := mul_le_mul_of_nonneg_right (h.bound x) (sq_nonneg u)
  have he : 0 ≤ r*F x ^ 2 / (θ+η*exp x)*u^2 - 2*s*(F x*(u*v)) +
      s^2/r*(θ*(v*v)+η*(exp x*(v*v))) := by
    have hh := div_nonneg (sq_nonneg (r*F x*u - s*(θ+η*exp x)*v)) (mul_pos hr hz).le
    apply hh.trans_eq
    field_simp
    ring
  linarith only [hi,he]

theorem Modes.integrate (p : Modes ι) (i j : ι) :
    (∫ t in (0:ℝ)..1, p.value t i j) =
      ∑ l, F (p.x l)*(p.w l i*p.w l j) := by
  unfold value F
  rw [intervalIntegral.integral_finsetSum (fun l _ =>
    (show Continuous (fun t => exp (t*p.x l)*(p.w l i*p.w l j)) by fun_prop).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_mul_const]

theorem Modes.weighted (p : Modes ι) (i j : ι) :
    (∫ t in (0:ℝ)..1, (1-t)*p.value t i j) =
      ∑ l, G (p.x l)*(p.w l i*p.w l j) := by
  simp only [value,G,mul_sum,← mul_assoc (1-_) (exp _)]
  rw [intervalIntegral.integral_finsetSum (fun l _ =>
    (show Continuous (fun t => (1-t)*exp (t*p.x l)*(p.w l i*p.w l j)) by fun_prop).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_mul_const]

theorem Price.finite (h : Price a b r θ η) (s : ℝ) (p : Modes ι) (i j : ι) :
    (∫ t in (0:ℝ)..1, (1-t)*p.value t i i) +
      2*s*(∫ t in (0:ℝ)..1, p.value t i j) ≤
    a*p.value 0 i i + b*(∫ t in (0:ℝ)..1, p.value t i i) +
      s^2/r*(θ*p.value 0 j j + η*p.value 1 j j) := by
  rw [p.weighted,p.integrate,p.integrate]
  simp only [Modes.value,zero_mul,one_mul,exp_zero,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun l _ => h.quad s (p.x l) (p.w l i) (p.w l j)
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.Price.finite
