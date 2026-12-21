module

public import CriticalQueryTrueResidualForestActualOriginalRowScale
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
noncomputable section

theorem forest_original_row_exp_choices (R k D B a : ℝ)
    (hR : 1≤R) (hkU : k≤2*R) (hD : 0≤D) (hDU : D≤2*R)
    (hB : 0≤B) (ha : 0<a) (ha1 : a≤1) :
    let θs := a/(128*R)
    let θr := a/(8*(B+1)^2)
    let ts := a*R^2
    let tr := a*R
    0≤θs ∧ 0≤θr ∧ θs*(D+1)≤1 ∧ θr*(B+1)≤1 ∧
      k*(θs*(D+1))^2-θs*ts≤-(a^2/256)*R^(99/100:ℝ) ∧
      ((B+1)^2≤4*R^(1/100:ℝ) →
        k*(θr*(B+1))^2-θr*tr≤-(a^2/256)*R^(99/100:ℝ)) := by
  dsimp only
  let θs := a/(128*R)
  let θr := a/(8*(B+1)^2)
  let ts := a*R^2
  let tr := a*R
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hθs : 0≤θs := by unfold θs; positivity
  have hθr : 0≤θr := by unfold θr; positivity
  have hD3 : D+1≤3*R := by linarith only [hDU,hR]
  have hb1 : 1≤B+1 := by linarith only [hB]
  have hb0 : 0<B+1 := zero_lt_one.trans_le hb1
  have hs : θs*(D+1)≤3*a/128 := (mul_le_mul_of_nonneg_left hD3 hθs).trans_eq
    (by unfold θs; field_simp; ring)
  have hr : θr*(B+1)=a/(8*(B+1)) := by unfold θr; field_simp; ring
  have hr1 : θr*(B+1)≤1 := by
    rw [hr]
    apply (div_le_iff₀ (by positivity : 0<8*(B+1))).mpr
    linarith only [hb1,ha1]
  have hR99 : R^(99/100:ℝ)≤R := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR
      (show (99/100:ℝ)≤1 by norm_num)
  refine ⟨hθs,hθr,hs.trans (by linarith only [ha1]),hr1,?_,?_⟩
  · have h := mul_le_mul hkU (pow_le_pow_left₀ (by positivity : 0≤θs*(D+1)) hs 2)
      (sq_nonneg _) (by positivity : 0≤2*R)
    change k*(θs*(D+1))^2-θs*ts≤_
    have he : θs*ts=a^2*R/128 := by unfold θs ts; field_simp; ring
    rw [he]
    nlinarith only [h,mul_le_mul_of_nonneg_left hR99 (show 0≤a^2/256 by positivity),
      mul_nonneg (sq_nonneg a) hR0.le]
  · intro hCap
    change k*(θr*(B+1))^2-θr*tr≤_
    have h := mul_le_mul_of_nonneg_right hkU (sq_nonneg (θr*(B+1)))
    have hE : 2*R*(θr*(B+1))^2-θr*tr=-(3/32:ℝ)*a^2*R/(B+1)^2 := by
      rw [hr]
      unfold θr tr
      field_simp
      ring
    have hExp := (sub_le_sub_right h (θr*tr)).trans_eq hE
    have hQ : R^(99/100:ℝ)/4≤R/(B+1)^2 := by
      apply (le_div_iff₀ (by positivity : 0<(B+1)^2)).mpr
      have hProd := mul_le_mul_of_nonneg_left hCap (show 0≤R^(99/100:ℝ)/4 by positivity)
      refine hProd.trans_eq ?_
      rw [div_mul_eq_mul_div]
      have hpow : R^(99/100:ℝ)*R^(1/100:ℝ)=R := by
        rw [←Real.rpow_add hR0,show (99/100:ℝ)+1/100=1 by norm_num,Real.rpow_one]
      calc
        _ = R^(99/100:ℝ)*R^(1/100:ℝ) := by ring
        _ = _ := hpow
    apply hExp.trans
    calc
      _ = -((3/32:ℝ)*a^2)*(R/(B+1)^2) := by ring
      _ ≤ -((3/32:ℝ)*a^2)*(R^(99/100:ℝ)/4) :=
        mul_le_mul_of_nonpos_left hQ (neg_nonpos.mpr (by positivity))
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg a) (Real.rpow_nonneg hR0.le (99/100))]

#print axioms forest_original_row_exp_choices
end
end JSP960.CriticalQuery.FixedSample
