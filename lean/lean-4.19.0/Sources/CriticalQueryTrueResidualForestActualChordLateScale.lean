module

public import CriticalQueryTrueResidualForestActualBothShapeGeometry
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
noncomputable section

/-- A concrete late-forest scale. This pays only the elementary
per-site rates; logarithmic template coefficients are separate. -/
theorem forest_actual_chord_box_at_late_scale (r k p N d u ε δ : ℝ)
    (hr : 1≤r) (hkR : k≤r^(21/50:ℝ))
    (hp : 0≤p) (hpR : p≤2/r) (hN : 0<N) (hNR : r^2/8≤N)
    (hdR : r/8≤d)
    (hε : 0≤ε) (hεR : ε≤1/r) (hδ : 0≤δ) (hδR : δ≤1/r^(99/100:ℝ))
    (huR : u≤1/r^(99/100:ℝ)) (hSparse : k^2*p≤1/r^(3/20:ℝ)) :
    let R := 8/r^(99/100:ℝ)
    1/d≤R ∧ k/N≤R ∧ k*p*ε≤R ∧ k*p*δ≤R ∧ p≤R ∧ u≤R ∧
      k*p*(k^2*p)^4≤R := by
  dsimp only
  have hr0 : 0<r := zero_lt_one.trans_le hr
  have hq : 0<r^(99/100:ℝ) := Real.rpow_pos_of_pos hr0 _
  have hqr : r^(99/100:ℝ)≤r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (99/100:ℝ)≤1)
  have h1R : 1/r≤1/r^(99/100:ℝ) := one_div_le_one_div_of_le hq hqr
  have hbase : 0≤1/r^(99/100:ℝ) := by positivity
  have h1 : 1/d≤8/r^(99/100:ℝ) := by
    have h := one_div_le_one_div_of_le (show 0<r/8 by positivity) hdR
    have h' : 1/(r/8)=8*(1/r) := by field_simp
    rw [h'] at h
    simp only [div_eq_mul_inv,one_mul] at *
    linarith only [h,h1R]
  have hkr : k≤r := hkR.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (21/50:ℝ)≤1))
  have hkp : k*p≤2 := by
    refine (mul_le_mul hkr hpR hp hr0.le).trans_eq ?_
    field_simp
  have h2 : k/N≤8/r^(99/100:ℝ) := by
    have hh : k/N≤r/(r^2/8) :=
      div_le_div_of_nonneg_right hkr hN.le |>.trans
        (div_le_div_of_nonneg_left hr0.le (by positivity) hNR)
    have he : r/(r^2/8)=8*(1/r) := by field_simp; ring
    rw [he] at hh
    simp only [div_eq_mul_inv,one_mul] at *
    linarith only [hh,h1R]
  have h3 : k*p*ε≤8/r^(99/100:ℝ) := by
    have h := mul_le_mul hkp hεR hε (by norm_num : (0:ℝ)≤2)
    simp only [div_eq_mul_inv,one_mul] at *
    linarith only [h,h1R,hbase]
  have h4 : k*p*δ≤8/r^(99/100:ℝ) := by
    have h := mul_le_mul hkp hδR hδ (by norm_num : (0:ℝ)≤2)
    simp only [div_eq_mul_inv,one_mul] at *
    linarith only [h,hbase]
  have h5 : p≤8/r^(99/100:ℝ) := by
    simp only [div_eq_mul_inv,one_mul] at *
    linarith only [hpR,h1R,hbase]
  have h6 : u≤8/r^(99/100:ℝ) := by
    simp only [div_eq_mul_inv,one_mul] at *
    linarith only [huR,hbase]
  refine ⟨h1,h2,h3,h4,h5,h6,?_⟩
  have hpow := pow_le_pow_left₀ (mul_nonneg (sq_nonneg k) hp) hSparse 4
  have hkP := mul_le_mul hkR hpR hp (Real.rpow_nonneg hr0.le _)
  have h := mul_le_mul hkP hpow (pow_nonneg (mul_nonneg (sq_nonneg k) hp) _) (by positivity)
  refine h.trans ?_
  have he : r^(21/50:ℝ)*(2/r)*(1/r^(3/20:ℝ))^4=2/r^(59/50:ℝ) := by
    rw [div_pow,one_pow,←Real.rpow_mul_natCast hr0.le]
    have hb : (3/20:ℝ)*(4:ℕ)=3/5 := by norm_num
    rw [hb]
    have hh : r^(59/50:ℝ)*r^(21/50:ℝ)=r*r^(3/5:ℝ) := by
      rw [←Real.rpow_add hr0]
      nth_rw 2 [←Real.rpow_one r]
      rw [←Real.rpow_add hr0]
      norm_num
    field_simp
    nlinarith only [hh]
  rw [he]
  have hq2 : r^(99/100:ℝ)≤r^(59/50:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hh := one_div_le_one_div_of_le hq hq2
  simp only [div_eq_mul_inv,one_mul] at *
  linarith only [hh,hbase]

end
end JSP960.CriticalQuery.Predictable

