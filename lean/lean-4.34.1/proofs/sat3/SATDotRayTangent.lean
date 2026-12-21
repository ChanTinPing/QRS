module

public import Response.SAT.Scores
public import SATDotRayBudget
@[expose] public section
open Finset MeasureTheory Real
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Tangent
open Response.SAT.Reflection
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def k : ℝ := -7/10
def r : ℝ := ((2000-3890*exp k)/343)/((100-170*exp k)/49)

theorem ex : 0.49658530379140 ≤ exp k ∧ exp k ≤ 0.49658530379142 := by
  have h := abs_le.mp (Real.exp_bound (x:=k) (n:=17) (by norm_num [k]) (by decide))
  norm_num [k,Finset.sum_range_succ,Nat.factorial] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem brack : 0.626086412 ≤ r ∧ r ≤ 0.626086413 := by
  have h : 0 < (100-170*exp k)/49 := by linarith only [ex.2]
  unfold r
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith only [ex.1,ex.2]

theorem apply_exp (A B C : ℝ) (f : ℝ → ℝ)
    (he : ∀ t : ℝ, f t = (k*(A+B*t+C*t^2)+(B+2*C*t))*exp (k*t)) :
    (∫ t in (0:ℝ)..1, f t) = (A+B+C)*exp k - A := by
  let g := fun t => (A+B*t+C*t^2)*exp (k*t)
  have hg (t : ℝ) : HasDerivAt g (f t) t := by
    have ht := hasDerivAt_id' t
    unfold g
    rw [he]
    convert (((ht.const_mul B).const_add A).add ((ht.pow 2).const_mul C)).mul
      (ht.const_mul k).exp using 1
    simp only [Pi.add_apply,Pi.pow_apply]
    ring
  have hc : Continuous f := by rw [funext he];fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g) (fun t _ => hg t)
    (hc.intervalIntegrable _ _)]
  simp [g]

theorem centered : (∫ t in (0:ℝ)..1, line r k t * t) = 0 := by
  have he := apply_exp (2000/343-100*r/49) (200/49-10*r/7) (10/7)
    (fun t => line r k t * t) (by intro t; unfold line k;ring)
  have h : 0 < (100-170*exp k)/49 := by linarith only [ex.2]
  have hr : r * ((100-170*exp k)/49) = (2000-3890*exp k)/343 := div_mul_cancel₀ _ h.ne'
  rw [he]
  linarith only [hr]

theorem integral_range :
    0 ≤ (∫ t in (0:ℝ)..1, line r k t) ∧ (∫ t in (0:ℝ)..1, line r k t) ≤ 0.132289363 := by
  have he := apply_exp (100/49-10*r/7) (10/7) 0
    (line r k) (by intro t; unfold line k;ring)
  rw [he]
  have hp : 0 ≤ 1-exp k := by linarith only [ex.2]
  constructor <;> linarith only [ex.1,ex.2,
    mul_le_mul_of_nonneg_right brack.1 hp,mul_le_mul_of_nonneg_right brack.2 hp]

#print axioms centered
#print axioms integral_range
end Response.SATSign.Middle.NorthFinite.Atom.Tangent
