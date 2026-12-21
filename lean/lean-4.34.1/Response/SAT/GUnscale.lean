module

public import Response.SAT.GRef
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Reflection
variable {ρ : Law} {A : ChannelLaw} {w : Domain → ℝ} {c : ℝ}

set_option maxHeartbeats 1300000 in
theorem billAt_meas (o : Bool) :
    Measurable (fun z : (((Node × Node) × State) × UnitInterval) × UnitInterval =>
      billAt z.1.1.1.1 z.1.1.1.2 (o,z.1.1.2) z.1.2 z.2) := by
  let f (z : Node) := u (atNode z)
  let g (z : Node) := v (atNode z)
  have hf : Measurable f := u_meas
  have hg : Measurable g := v_meas
  have hu (z : Node) : u (atNode z) = f z := rfl
  have hv (z : Node) : v (atNode z) = g z := rfl
  cases o <;> simp only [billAt,raw,hu,hv,pre,post,Green.priors,Green.planes,Green.model,
    Green.Coeff.eval,Green.bend,Green.plane,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

theorem pay_meas (ρ : Law) (A : ChannelLaw) : Measurable (Function.uncurry (pay ρ A)) := by
  unfold Function.uncurry pay
  apply Finset.measurable_sum
  intro o _
  exact ((((billAt_meas o).stronglyMeasurable.integral_prod_right'
    (ν := ρ.toMeasure)).integral_prod_right' (ν := ρ.toMeasure)).integral_prod_right'
      (ν := coupled A A)).measurable

theorem unscale (hr : Regular ρ) (h : SafeArm A) (hc : 0 ≤ c) (g : Gauge w)
    (hb : Budget ρ A c w) (x y : Node) :
    ref ρ x y - c*pay ρ A x y =
      (amp x*w (atNode x))*(amp y*w (atNode y))*
        (K ρ w (atNode x) (atNode y) - L ρ A c w (atNode x) (atNode y)) := by
  have hx := g.pos (atNode x)
  have hy := g.pos (atNode y)
  rw [mul_sub]
  congr 1
  · unfold ref K
    field_simp
  rw [expand hr h hc g hb,pay,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  simp only [entry,kernel,billAt,integral_const_mul,integral_div]
  field_simp

end Response.SAT.Frame