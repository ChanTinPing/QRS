module

public import Response.SAT.Green
public import Response.Observation.Delta
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open MeasureTheory Real Set intervalIntegral
noncomputable section
namespace Response.SAT.Green
open Observation
variable {a b c d : ℝ}

private theorem affine_continuous (a b : ℝ) : Continuous (fun x : ℝ => a + b*x) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem log_line (h : ∀ x ∈ unit, 0 < a+b*x) :
    Two (fun x => logCost (a+b*x)) (fun x => b*log (a+b*x)+b)
      (fun x => b^2/(a+b*x)) where
  first := by
    intro x hx
    have hh : HasDerivAt (fun x => a+b*x) b x := by
      simpa using (((hasDerivAt_id' x).const_mul b).const_add a)
    have hp := h x hx
    unfold logCost
    convert hh.mul (hh.log hp.ne') using 1
    field_simp
  second := by
    intro x hx
    have hh : HasDerivAt (fun x => a+b*x) b x := by
      simpa using (((hasDerivAt_id' x).const_mul b).const_add a)
    have hp := h x hx
    convert ((hh.log hp.ne').const_mul b).add_const b using 1
    field_simp
  cont := continuousOn_const.div (affine_continuous a b).continuousOn (fun x hx => (h x hx).ne')

set_option maxHeartbeats 800000 in
theorem quotient (h : ∀ x ∈ unit, 0 < a+b*x) (c d : ℝ) :
    Two (fun x => (c+d*x)^2/(a+b*x))
      (fun x => 2*d*(c+d*x)/(a+b*x)-b*((c+d*x)/(a+b*x))^2)
      (fun x => 2*(a*d-b*c)^2/(a+b*x)^3) := by
  have hh (u v x : ℝ) : HasDerivAt (fun x => u+v*x) v x := by
    simpa using (((hasDerivAt_id' x).const_mul v).const_add u)
  constructor
  · intro x hx
    have hp := h x hx
    convert ((hh c d x).pow 2).div (hh a b x) hp.ne' using 1
    norm_num
    field_simp
  · intro x hx
    have hp := h x hx
    convert (((hh c d x).const_mul (2*d)).div (hh a b x) hp.ne').sub
      ((((hh c d x).div (hh a b x) hp.ne').pow 2).const_mul b) using 1
    norm_num
    field_simp
    ring
  exact continuousOn_const.div ((affine_continuous a b).pow 3).continuousOn
    (fun x hx => pow_ne_zero 3 (h x hx).ne')

def plane (a b c d x y : ℝ) := a+c*y+(b+d*y)*x
def bend (a b c d x y : ℝ) := 2*(a*d-b*c)^2/(plane a b c d x y)^3

theorem bend_eq {x : ℝ} (h : ∀ y ∈ unit, 0 < plane a b c d x y)
    {q : ℝ} (hq : q ∈ unit) :
    (∫ y in (0:ℝ)..1, kernel q y*bend a b c d x y) =
      gap q (fun y => (b+d*y)^2/plane a b c d x y) := by
  have he (y : ℝ) : plane a b c d x y = a+b*x+(c+d*x)*y := by unfold plane; ring
  have hh := quotient (a := a+b*x) (b := c+d*x)
    (fun y hy => by rw [← he]; exact h y hy) b d
  simp only [bend,he,← show (a+b*x)*d-(c+d*x)*b = a*d-b*c by ring]
  exact hh.formula hq

theorem first_gap (h : ∀ x ∈ unit, ∀ y ∈ unit, 0 < plane a b c d x y)
    {p : ℝ} (hp : p ∈ unit) {y : ℝ} (hy : y ∈ unit) :
    (∫ x in (0:ℝ)..1, kernel p x*((b+d*y)^2/plane a b c d x y)) =
      gap p (fun x => logCost (plane a b c d x y)) :=
  (log_line (a := a+c*y) (b := b+d*y) (fun x hx => h x hx y hy)).formula hp
def double (p q : ℝ) (F : ℝ → ℝ → ℝ) := gap q (fun y => gap p (fun x => F x y))

theorem double_eq (h : ∀ x ∈ unit, ∀ y ∈ unit, 0 < plane a b c d x y)
    {p q : ℝ} (hp : p ∈ unit) (hq : q ∈ unit) :
    (∫ x in (0:ℝ)..1, kernel p x*(∫ y in (0:ℝ)..1, kernel q y*bend a b c d x y)) =
      double p q (fun x y => logCost (plane a b c d x y)) := by
  let f (y x : ℝ) := kernel p x*((b+d*y)^2/plane a b c d x y)
  have hplane (y : ℝ) : Continuous (fun x : ℝ => plane a b c d x y) :=
    affine_continuous (a+c*y) (b+d*y)
  have hi {y : ℝ} (hy : y ∈ unit) : IntervalIntegrable (f y) volume 0 1 :=
    (show ContinuousOn (f y) unit from
      (show Continuous (kernel p) by unfold kernel; fun_prop).continuousOn.mul
        (continuousOn_const.div (hplane y).continuousOn (fun x hx => (h x hx y hy).ne'))
      ).intervalIntegrable_of_Icc zero_le_one
  have h₀ : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
  trans ∫ x in (0:ℝ)..1, ((1-q)*f 0 x+q*f 1 x-f q x)
  · refine integral_congr (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rw [bend_eq (h x hx) hq]
    unfold gap f
    ring
  rw [integral_sub (((hi h₀).const_mul _).add ((hi h₁).const_mul _)) (hi hq),
    integral_add ((hi h₀).const_mul _) ((hi h₁).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold f
  rw [first_gap h hp h₀,first_gap h hp h₁,first_gap h hp hq]
  rfl
end Response.SAT.Green
