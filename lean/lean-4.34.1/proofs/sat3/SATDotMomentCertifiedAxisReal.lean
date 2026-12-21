module

public import SATDotMomentAxisLedger
public import SATDotMomentCurves
@[expose] public section

/-! Compose the integer axis ledger with the true tangent, not its
endpoint value. This keeps the rounded endpoint affine on its panel. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Real

theorem divided_bracket {W R n l h : ℝ} (hW : 0<W) (hR : 0<R)
    (hlo : l^2*W≤n*R^2) (hhi : n*R^2≤h^2*W) :
    (l/R)^2≤n/W ∧ n/W≤(h/R)^2 := by
  rw [div_pow,div_pow]
  constructor
  · apply (div_le_div_iff₀ (pow_pos hR _) hW).2 hlo
  · apply (div_le_div_iff₀ hW (pow_pos hR _)).2 hhi

theorem x_endpoint_ledger_sound {C q R U l h Y w e β x m : ℝ}
    (hC : 0<C) (hq : 0<q) (hR : 0<R) (hU : 0<U)
    (hl : 0<l) (hh : 0<h) (hY : 0≤Y) (hw : 0≤w)
    (hm : 0<1-(Y/q)*m)
    (hbr : (l/R)^2≤1-(Y/q)*m ∧ 1-(Y/q)*m≤(h/R)^2)
    (he : e/(2*C)=x-m)
    (hA : let t := if x<m then l else h
      β*4*C*q^2*h*t^3 ≤ U*w*(4*C*q*t^3*R+e*Y*h*R^3)) :
    β/U ≤ (w/q)*(1/√(1-(Y/q)*m)+(x-m)*((Y/q)/(2*(√(1-(Y/q)*m))^3))) := by
  let t := if x<m then l else h
  have ht : 0<t := by
    dsimp [t]
    split_ifs
    · exact hl
    · exact hh
  have ht' : t/R = if x<m then l/R else h/R := by
    dsimp [t]
    split_ifs <;> rfl
  have h₀ := x_paid_axis_sound hC hq hR hU hh ht hA
  rw [he,ht'] at h₀
  have h₁ := x_endpoint_to_tangent (x:=x) (m:=m) (div_nonneg hY hq.le) hm
    (div_pos hl hR) (div_pos hh hR) hbr
  exact h₀.trans (mul_le_mul_of_nonneg_left h₁ (div_nonneg hw hq.le))

theorem p_endpoint_ledger_sound {C q R U l h Q e α p m : ℝ}
    (hC : 0<C) (hq : 0<q) (hR : 0<R) (hU : 0<U)
    (hl : 0<l) (hh : 0<h) (hQ : 0≤Q) (hH : h≤R)
    (hm : 0<1-(Q/q)*m)
    (hbr : (l/R)^2≤1-(Q/q)*m ∧ 1-(Q/q)*m≤(h/R)^2)
    (he : e/(2*C)=p-m)
    (hA : let t := if p<m then l else h
      α*4*C*q*R^2*t ≤ U*(2*C*q*t*(R-h)^2+e*Q*(R-t)*R^2)) :
    α/U ≤ (1-√(1-(Q/q)*m))^2/2+(p-m)*((Q/q)/2)*(1/√(1-(Q/q)*m)-1) := by
  let t := if p<m then l else h
  have ht : 0<t := by
    dsimp [t]
    split_ifs
    · exact hl
    · exact hh
  have ht' : t/R = if p<m then l/R else h/R := by
    dsimp [t]
    split_ifs <;> rfl
  have h₀ := p_axis_sound (t:=t) hC hq hR hU ht hA
  rw [he,ht'] at h₀
  exact h₀.trans (p_endpoint_to_tangent (p:=p) (m:=m) (div_nonneg hQ hq.le) hm
    (div_pos hl hR) (div_pos hh hR) ((div_le_one hR).2 hH) hbr)

#print axioms divided_bracket
#print axioms x_endpoint_ledger_sound
#print axioms p_endpoint_ledger_sound
end Response.SATSign.DotMoment

