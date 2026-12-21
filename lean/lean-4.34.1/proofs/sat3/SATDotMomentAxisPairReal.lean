module

public import SATDotMomentCertifiedAxisReal
@[expose] public section

/-! A single midpoint square bracket feeds both endpoints in the exact
signed axis ledger. The endpoint displacement and denominator are
derived, not supplied again as hypotheses. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Real

theorem midpoint_geometry {C a b : ℝ} (hC : 0<C) (hab : a<b) :
    a/C<(a+b)/(2*C) ∧ (a+b)/(2*C)<b/C ∧
    (a-b)/(2*C)=a/C-(a+b)/(2*C) ∧ (b-a)/(2*C)=b/C-(a+b)/(2*C) := by
  have hD : 0<2*C := by positivity
  have ea : (a/C)*(2*C)=2*a := by field_simp [hC.ne']
  have eb : (b/C)*(2*C)=2*b := by field_simp [hC.ne']
  refine ⟨(lt_div_iff₀ hD).2 ?_,(div_lt_iff₀ hD).2 ?_,?_,?_⟩
  · rw [ea]
    linarith only [hab]
  · rw [eb]
    linarith only [hab]
  · field_simp [hC.ne']
    ring
  · field_simp [hC.ne']
    ring

theorem midpoint_bracket {C q R a b Y l h : ℝ}
    (hC : 0<C) (hq : 0<q) (hR : 0<R)
    (h₀ : l^2*(2*C*q) ≤ (2*C*q-(a+b)*Y)*R^2)
    (h₁ : (2*C*q-(a+b)*Y)*R^2 ≤ h^2*(2*C*q)) :
    (l/R)^2 ≤ 1-(Y/q)*((a+b)/(2*C)) ∧
      1-(Y/q)*((a+b)/(2*C)) ≤ (h/R)^2 := by
  have e : (2*C*q-(a+b)*Y)/(2*C*q) = 1-(Y/q)*((a+b)/(2*C)) := by
    field_simp [hC.ne',hq.ne']
  rw [←e]
  exact divided_bracket (by positivity) hR h₀ h₁

theorem paired_old_axes {C q R U a b Y w l h L P : ℝ}
    (hC : 0<C) (hq : 0<q) (hR : 0<R) (hU : 0<U) (hab : a<b)
    (hl : 0<l) (hh : 0<h) (hY : 0≤Y) (hw : 0≤w)
    (h₀ : l^2*(2*C*q) ≤ (2*C*q-(a+b)*Y)*R^2)
    (h₁ : (2*C*q-(a+b)*Y)*R^2 ≤ h^2*(2*C*q))
    (hL : L*4*C*q^2*h*l^3 ≤ U*w*(4*C*q*l^3*R+(a-b)*Y*h*R^3))
    (hP : P*4*C*q^2*h*h^3 ≤ U*w*(4*C*q*h^3*R+(b-a)*Y*h*R^3)) :
    let m := (a+b)/(2*C)
    let f := fun x : ℝ => (w/q)*(1/√(1-(Y/q)*m)+(x-m)*((Y/q)/(2*(√(1-(Y/q)*m))^3)))
    L/U ≤ f (a/C) ∧ P/U ≤ f (b/C) := by
  have hg := midpoint_geometry hC hab
  have hbr := midpoint_bracket hC hq hR h₀ h₁
  have hm : 0 < 1-(Y/q)*((a+b)/(2*C)) := (pow_pos (div_pos hl hR) _).trans_le hbr.1
  dsimp only
  refine ⟨x_endpoint_ledger_sound hC hq hR hU hl hh hY hw hm hbr hg.2.2.1 ?_,
    x_endpoint_ledger_sound hC hq hR hU hl hh hY hw hm hbr hg.2.2.2 ?_⟩
  · simpa only [ite_eq_left hg.1] using hL
  · simpa only [ite_eq_right (not_lt.mpr hg.2.1.le)] using hP

theorem paired_p_axes {C q R U a b Y l h L P : ℝ}
    (hC : 0<C) (hq : 0<q) (hR : 0<R) (hU : 0<U) (hab : a<b)
    (hl : 0<l) (hh : 0<h) (hY : 0≤Y) (hH : h≤R)
    (h₀ : l^2*(2*C*q) ≤ (2*C*q-(a+b)*Y)*R^2)
    (h₁ : (2*C*q-(a+b)*Y)*R^2 ≤ h^2*(2*C*q))
    (hL : L*4*C*q*R^2*l ≤ U*(2*C*q*l*(R-h)^2+(a-b)*Y*(R-l)*R^2))
    (hP : P*4*C*q*R^2*h ≤ U*(2*C*q*h*(R-h)^2+(b-a)*Y*(R-h)*R^2)) :
    let m := (a+b)/(2*C)
    let f := fun p : ℝ => (1-√(1-(Y/q)*m))^2/2+
      (p-m)*((Y/q)/2)*(1/√(1-(Y/q)*m)-1)
    L/U ≤ f (a/C) ∧ P/U ≤ f (b/C) := by
  have hg := midpoint_geometry hC hab
  have hbr := midpoint_bracket hC hq hR h₀ h₁
  have hm : 0 < 1-(Y/q)*((a+b)/(2*C)) := (pow_pos (div_pos hl hR) _).trans_le hbr.1
  dsimp only
  refine ⟨p_endpoint_ledger_sound hC hq hR hU hl hh hY hH hm hbr hg.2.2.1 ?_,
    p_endpoint_ledger_sound hC hq hR hU hl hh hY hH hm hbr hg.2.2.2 ?_⟩
  · simpa only [ite_eq_left hg.1] using hL
  · simpa only [ite_eq_right (not_lt.mpr hg.2.1.le)] using hP

#print axioms midpoint_bracket
#print axioms paired_old_axes
#print axioms paired_p_axes
end Response.SATSign.DotMoment

