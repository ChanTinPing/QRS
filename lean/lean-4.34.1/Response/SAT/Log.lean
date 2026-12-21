module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Real Set
noncomputable section
namespace Response.SAT.Shape

def poly (x : ℝ) := x+x^2/2+x^3/3+x^4/4
def lower (x : ℝ) := poly x+4*x^5/15

theorem poly_deriv (x : ℝ) :
    HasDerivAt poly (1+x+x^2+x^3) x := by
  convert (((hasDerivAt_id' x).add ((hasDerivAt_pow 2 x).div_const 2)).add
    ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 4 x).div_const 4) using 1
  · rfl
  norm_num

theorem increasing {f g : ℝ → ℝ} (hf : ∀ t ∈ Icc (0:ℝ) (1/4), HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) (1/4), 0 ≤ g t) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/4)) :
    f 0 ≤ f x := by
  have hd : DifferentiableOn ℝ f (Icc 0 (1/4)) :=
    fun t ht => (hf t ht).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1/4)) hd.continuousOn (hd.mono interior_subset)
    (fun t ht => by rw [(hf t (interior_subset ht)).deriv]; exact hg t (interior_subset ht))
  exact hm (by norm_num) hx hx.1

theorem log_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/4)) :
    -lower x ≤ log (1-x) ∧ log (1-x) ≤ -poly x := by
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/4)) :
      HasDerivAt (fun s => log (1-s)) (-1/(1-t)) t :=
    ((hasDerivAt_id' t).const_sub 1).log (by linarith [ht.2])
  have hl (t : ℝ) : HasDerivAt lower ((1+t+t^2+t^3)+4*t^4/3) t := by
    convert (poly_deriv t).add (((hasDerivAt_pow 5 t).const_mul 4).div_const 15) using 1
    · rfl
    norm_num
    ring
  have h₁ := increasing (fun t ht => (he t ht).add (hl t)) (fun t ht => by
    have hp : 0 < 1-t := by linarith [ht.2]
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ 1-4*t by linarith [ht.2]) (show 0 ≤ t^4 by positivity)]) hx
  have h₂ := increasing (fun t ht => ((he t ht).add (poly_deriv t)).neg) (fun t ht => by
    have hp : 0 < 1-t := by linarith [ht.2]
    field_simp
    nlinarith only [show 0 ≤ t^4 by positivity]) hx
  simp only [Pi.add_apply,Pi.neg_apply,sub_zero,log_one,zero_add,
    show lower 0 = 0 by norm_num [lower,poly],show poly 0 = 0 by norm_num [poly]] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]
end Response.SAT.Shape
