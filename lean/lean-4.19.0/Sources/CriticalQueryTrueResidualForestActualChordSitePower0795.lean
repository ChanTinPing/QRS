module

public import CriticalQueryTrueResidualForestActualChordSitePoly
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
noncomputable section

/-- The per-site error retains slack even allowing a positive power bound
for the largest observed degree in the edited forest. -/
theorem forest_chord_site_power_0795 (L : ℕ) :
    ∃ C > (0:ℝ), ∃ W : ℕ, ∀ (r N k p u ε δ d : ℝ) (b : ℕ),
      1≤r → 0<N → r^2/8≤N → r/64≤d →
      0≤k → k≤r → 0≤p → p≤16/r → 0≤u → u≤r^(-9/10:ℝ) →
      0≤ε → ε≤1/r → 0≤δ → δ≤r^(-9/10:ℝ) →
      k^2*p≤r^(-3/20:ℝ) →
      ((b+3:ℕ):ℝ)^W≤r^(1/20:ℝ) →
      forestChordTotalSiteRate N k p u ε δ d b L 7≤C*r^(-17/20:ℝ) := by
  obtain ⟨C,hC,W,h⟩ := forest_chord_total_site_small_of_power_inputs L 7
  refine ⟨64*C,by positivity,W,?_⟩
  intro r N k p u ε δ d b hr hN hNR hd hk hkr hp hpr hu hur hε hεr hδ hδr hsp hWidth
  have r0 : 0<r := zero_lt_one.trans_le hr
  have d0 : 0<d := (by positivity : 0<r/64).trans_le hd
  have hb : 0<r^(-9/10:ℝ) := Real.rpow_pos_of_pos r0 _
  have hb1 : r^(-9/10:ℝ)≤1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (-9/10:ℝ)≤0)
  have hb2 : 1/r≤r^(-9/10:ℝ) := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  let R := 64*r^(-9/10:ℝ)
  have rR : 0≤R := by unfold R; positivity
  have hkp : k*p≤16 := (mul_le_mul hkr hpr hp r0.le).trans_eq (by field_simp)
  have hD : 1/d≤R := by
    have hh := one_div_le_one_div_of_le (by positivity : 0<r/64) hd
    have ee : 1/(r/64)=64*(1/r) := by field_simp
    rw [ee] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hb2 (by norm_num))
  have hK : k/N≤R := by
    have hh := (div_le_div_of_nonneg_right hkr hN.le).trans
      (div_le_div_of_nonneg_left r0.le (by positivity : 0<r^2/8) hNR)
    have ee : r/(r^2/8)=8*(1/r) := by field_simp; ring
    rw [ee] at hh
    exact hh.trans (by unfold R; nlinarith only [hb2,hb])
  have hE : k*p*ε≤R := (mul_le_mul hkp (hεr.trans hb2) hε (by norm_num)).trans
    (by change _ ≤ 64*r^(-9/10:ℝ); nlinarith only [hb])
  have hDel : k*p*δ≤R := (mul_le_mul hkp hδr hδ (by norm_num)).trans
    (by change _ ≤ 64*r^(-9/10:ℝ); nlinarith only [hb])
  have hP : p≤R := by
    have hU := mul_le_mul_of_nonneg_left hb2 (show (0:ℝ)≤16 by norm_num)
    rw [show (16:ℝ)*(1/r)=16/r by ring] at hU
    exact hpr.trans (hU.trans (by unfold R; nlinarith only [hb]))
  have hU : u≤R := hur.trans (by change _ ≤ 64*r^(-9/10:ℝ); nlinarith only [hb])
  have hT : k*p*(k^2*p)^7≤R := by
    have hpow := pow_le_pow_left₀ (mul_nonneg (sq_nonneg k) hp) hsp 7
    have hff : (r^(-3/20:ℝ))^7≤r^(-9/10:ℝ) := by
      rw [←Real.rpow_mul_natCast r0.le]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    exact (mul_le_mul hkp (hpow.trans hff) (by positivity) (by norm_num)).trans
      (by change _ ≤ 64*r^(-9/10:ℝ); nlinarith only [hb])
  refine (h N k p u ε δ d R b hN d0 hk hp hu hε (hεr.trans (hb2.trans hb1))
    hδ (hδr.trans hb1) rR hD hK hE hDel hP hU hT).trans ?_
  change C*((b+3:ℕ):ℝ)^W*R≤64*C*r^(-17/20:ℝ)
  have hBig := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidth hC.le) rR
  refine hBig.trans_eq ?_
  unfold R
  rw [show C*r^(1/20:ℝ)*(64*r^(-9/10:ℝ))=
    64*C*(r^(1/20:ℝ)*r^(-9/10:ℝ)) by ring,←Real.rpow_add r0]
  congr 2
  norm_num

#print axioms forest_chord_site_power_0795
end
end JSP960.CriticalQuery.Predictable


