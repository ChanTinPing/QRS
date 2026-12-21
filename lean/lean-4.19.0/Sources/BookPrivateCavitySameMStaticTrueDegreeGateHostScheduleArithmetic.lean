module

public import TerminalDegreeNativePredictorGridBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section

theorem degree_gate_physical_schedule_numbers (N p C L : ℝ)
    (hN : 0<N) (hp : 0<p) (hC : 1≤C) (hL : 0<L) :
    let h := N*p^2
    let A := 100*C^2
    let D := 3*N*p
    let F := N^2*p*h/18
    let q := (√h)⁻¹
    let ζ := L/(√N*p)
    (4*(C*q)^2≤A/h) ∧
    N*(D*(C*q)/F)^2≤(A/(N^2*p^3))^2 ∧
    2*D*((C*q*ζ)*(C*q*N^2*p^2*h^2)/F^2)≤
      (A*√L/(N*√(√N)*p))^2 := by
  intro h A D F q ζ
  let z := √N
  let w := √z
  have hz : 0<z := sqrt_pos.mpr hN
  have hw : 0<w := sqrt_pos.mpr hz
  have hN' : z^2=N := sq_sqrt hN.le
  have hz' : w^2=z := sq_sqrt hz.le
  have hh : 0<h := by dsimp [h]; positivity
  have hq : q=(z*p)⁻¹ := by
    dsimp [q,h,z]
    rw [sqrt_mul hN.le,sqrt_sq hp.le]
  have hq2 : q^2=1/h := by
    dsimp [q]
    rw [inv_pow,sq_sqrt hh.le,one_div]
  have hF : 0<F := by dsimp [F]; positivity
  have hC0 : 0<C := zero_lt_one.trans_le hC
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨?_,?_,?_⟩
  · rw [mul_pow,hq2,mul_one_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by dsimp [A]; nlinarith [sq_nonneg C]) hh.le
  · have hRatio : D*(C*q)/F=(54*C)/(N*z*p*h) := by
      rw [hq]
      dsimp [D,F]
      field_simp [hN.ne',hp.ne',hh.ne',hz.ne']
      ; ring
    have hEq : N*((54*C)/(N*z*p*h))^2=(54*C)^2/(N^2*p^3)^2 := by
      simp only [div_pow,mul_pow,hN']
      dsimp [h]
      field_simp [hN.ne',hp.ne']
      ; ring
    rw [hRatio,hEq,div_pow]
    have haC : 54*C≤A := by dsimp [A]; nlinarith [mul_nonneg hC0.le (sub_nonneg.mpr hC)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) haC 2) (by positivity)
  · have hEq : 2*D*((C*q*ζ)*(C*q*N^2*p^2*h^2)/F^2)=
      1944*C^2*L/(N^2*z*p^2) := by
      rw [show (C*q*ζ)*(C*q*N^2*p^2*h^2)=C^2*q^2*ζ*N^2*p^2*h^2 by ring,hq2]
      change 2*D*((C^2*(1/h)*(L/(z*p))*N^2*p^2*h^2)/F^2)=_
      dsimp only [D,F,h]
      field_simp [hN.ne',hz.ne',hp.ne'] ; ring
    rw [hEq]
    change _≤(A*√L/(N*w*p))^2
    simp only [div_pow,mul_pow,hz',sq_sqrt hL.le]
    have hCoef : 1944*C^2≤A^2 := by
      dsimp [A]
      have hC2 : 1≤C^2 := by nlinarith [sq_nonneg (C-1)]
      nlinarith only [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC2),sq_nonneg C]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef hL.le) (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
