module

public import SATDotMomentPanels
@[expose] public section

/-! The division-free endpoint ledgers, with all positive denominators
visible. Here e is twice the displacement from the panel midpoint in
integer grid units. -/
namespace Response.SATSign.DotMoment

theorem x_paid_axis_sound {C q R U h t Y w e β : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hR : 0 < R) (hU : 0 < U) (hh : 0 < h) (ht : 0 < t)
    (hA : β*4*C*q^2*h*t^3 ≤ U*w*(4*C*q*t^3*R+e*Y*h*R^3)) :
    β/U ≤ (w/q)*(1/(h/R)+(e/(2*C))*((Y/q)/(2*(t/R)^3))) := by
  let M := U*4*C*q^2*h*t^3
  have hM : 0 < M := by dsimp [M]; positivity
  refine le_of_mul_le_mul_right ?_ hM
  have e₀ : (β/U)*M = β*4*C*q^2*h*t^3 := by
    dsimp [M]
    field_simp [hU.ne']
  have e₁ : ((w/q)*(1/(h/R)+(e/(2*C))*((Y/q)/(2*(t/R)^3))))*M =
      U*w*(4*C*q*t^3*R+e*Y*h*R^3) := by
    dsimp [M]
    field_simp [hC.ne',hq.ne',hR.ne',hh.ne',ht.ne']
    ring
  rwa [e₀,e₁]

theorem p_axis_sound {C q R U h t Q e α : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hR : 0 < R) (hU : 0 < U) (ht : 0 < t)
    (hA : α*4*C*q*R^2*t ≤ U*(2*C*q*t*(R-h)^2+e*Q*(R-t)*R^2)) :
    α/U ≤ (1-h/R)^2/2 + (e/(2*C))*((Q/q)/2)*(1/(t/R)-1) := by
  let M := U*4*C*q*R^2*t
  have hM : 0 < M := by dsimp [M]; positivity
  refine le_of_mul_le_mul_right ?_ hM
  have e₀ : (α/U)*M = α*4*C*q*R^2*t := by
    dsimp [M]
    field_simp [hU.ne']
  have e₁ : ((1-h/R)^2/2 + (e/(2*C))*((Q/q)/2)*(1/(t/R)-1))*M =
      U*(2*C*q*t*(R-h)^2+e*Q*(R-t)*R^2) := by
    dsimp [M]
    field_simp [hC.ne',hq.ne',hR.ne',ht.ne']
    ring
  rwa [e₀,e₁]

#print axioms x_paid_axis_sound
#print axioms p_axis_sound
end Response.SATSign.DotMoment

