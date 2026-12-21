module

public import TrueFourCycleSameMOrdinaryThickRawLedger
@[expose] public section

/-! Source-only scalar terminal-unit envelope; all constants are
uniform until the fixed quarter handoff. -/
namespace JSP960.TrueFourCycle
open Real
noncomputable section

theorem ordinary_quarter_scaled_step_numbers (N p P w x : ℝ)
    (hN : 1≤N) (hp : 0<p) (hP : 1≤P) (_hw : 0≤w) (hx : 0≤x)
    (hw' : w≤1/(N^2*p^4)) (hx' : x≤12/(N^2*p)) :
    let d := N*p
    let h := N*p^2
    let k := √h
    let F₀ := 4096*P^3*d/√k
    let Y := 256*N^2*h^2
    16*w*(F₀+4096*h+6*x^2*Y)≤
      1073741824*(P^3*N^(-(5/4:ℝ))*p^(-(7/2:ℝ))+N^(-(1:ℝ))*p^(-(2:ℝ))) ∧
    16*w*(4096*d*h+4*x*Y)≤262144*p⁻¹ := by
  intro d h k F₀ Y
  have hN0 : 0<N := zero_lt_one.trans_le hN
  have hP0 : 0<P := zero_lt_one.trans_le hP
  have hH : 0<h := by unfold h; positivity
  have hk0 : 0<k := Real.sqrt_pos.mpr hH
  have hY : 0≤Y := by unfold Y; positivity
  have hF : 0≤F₀ := by unfold F₀ d; positivity
  have hW : 0≤1/(N^2*p^4) := by positivity
  have hDepth : √k=N^(1/4:ℝ)*p^(1/2:ℝ) := by
    unfold k h
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hH.le,Real.mul_rpow hN0.le (sq_nonneg p),
      ←Real.rpow_natCast p 2,←Real.rpow_mul hp.le]
    congr 2 <;> norm_num
  have hFluxEq : (16*(1/(N^2*p^4)))*F₀=65536*(P^3*N^(-(5/4:ℝ))*p^(-(7/2:ℝ))) := by
    unfold F₀ d
    rw [hDepth,Real.rpow_neg hN0.le,Real.rpow_neg hp.le]
    have hNpow : N^(5/4:ℝ)=N*N^(1/4:ℝ) := by
      rw [show (5/4:ℝ)=1+1/4 by norm_num,Real.rpow_add hN0,Real.rpow_one]
    have hppow : p^(7/2:ℝ)*p=p^4*p^(1/2:ℝ) := by
      rw [←Real.rpow_natCast p 4]
      calc
        _ = p^(7/2:ℝ)*p^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hp,←Real.rpow_add hp]; congr 1; norm_num
    rw [hNpow]
    field_simp [hN0.ne',hp.ne',(Real.rpow_pos_of_pos hN0 (1/4:ℝ)).ne',
      (Real.rpow_pos_of_pos hp (1/2:ℝ)).ne',(Real.rpow_pos_of_pos hp (7/2:ℝ)).ne']
    nlinarith only [congrArg (fun z=>P^3*N^2*N^(1/4:ℝ)*z) hppow]
  have hFlux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ)≤16)) hF
  rw [hFluxEq] at hFlux
  have hT : 16*w*(4096*h)≤65536*(1/(N*p^2)) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ)≤16)) (by positivity : 0≤4096*h)).trans_eq ?_
    unfold h
    field_simp [hN0.ne',hp.ne']
    ring
  have hRe : 16*w*(6*x^2*Y)≤3538944*(1/(N*p^2)) := by
    have H := pow_le_pow_left₀ hx hx' 2
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ)≤16))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤6)) hY)
      (by positivity) (by positivity)).trans ?_
    have HN : N≤N^2 := by rw [pow_two]; exact le_mul_of_one_le_right hN0.le hN
    calc
      _ = 3538944*(1/(N^2*p^2)) := by unfold Y h; field_simp [hN0.ne',hp.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one
        (by positivity) (mul_le_mul_of_nonneg_right HN (sq_nonneg p))) (by norm_num)
  have hDen : 1/(N*p^2)=N^(-(1:ℝ))*p^(-(2:ℝ)) := by rw [Real.rpow_neg hN0.le,
    Real.rpow_neg hp.le,Real.rpow_one,Real.rpow_two,one_div,mul_inv]
  have hD : 0≤N^(-(1:ℝ))*p^(-(2:ℝ)) := by positivity
  have hLead : 0≤P^3*N^(-(5/4:ℝ))*p^(-(7/2:ℝ)) := by positivity
  constructor
  · rw [hDen] at hT hRe
    nlinarith only [hT,hRe,hFlux,hD,hLead]
  · have H1 : 16*w*(4096*d*h)≤65536*p⁻¹ := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ)≤16)) (by unfold d; positivity)).trans_eq ?_
      unfold d h
      field_simp [hN0.ne',hp.ne']
      ring
    have H2 : 16*w*(4*x*Y)≤196608*p⁻¹ := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ)≤16))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ)≤4)) hY)
        (by positivity) (by positivity)).trans_eq ?_
      unfold Y h
      field_simp [hN0.ne',hp.ne']
      ring
    linarith only [H1,H2]

#print axioms ordinary_quarter_scaled_step_numbers
end
end JSP960.TrueFourCycle
