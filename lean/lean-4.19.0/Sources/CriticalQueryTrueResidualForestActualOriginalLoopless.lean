module

public import CriticalQueryTrueResidualForestActualOriginalDensitySource
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
noncomputable section

theorem forest_original_density_nominal_to_loopless
    (N d q E : ℝ) (hN : 1<N) (hd : 0<d)
    (h : |q-d/N|≤(d/N)*E) :
    |q-d/(N-1)|≤(d/(N-1))*(E+1/N) := by
  have hN0 : 0<N := zero_lt_one.trans hN
  have hn1 : 0<N-1 := sub_pos.mpr hN
  have hE : 0≤E := by
    by_contra hNeg
    have hh : E<0 := lt_of_not_ge hNeg
    have hlt := mul_neg_of_pos_of_neg (show 0<d/N by positivity) hh
    exact (not_lt_of_ge ((abs_nonneg _).trans h)) hlt
  have hv : d/N≤d/(N-1) :=
    div_le_div_of_nonneg_left hd.le hn1 (sub_le_self _ zero_le_one)
  have he : d/N-d/(N-1)=-(d/(N-1))*(1/N) := by field_simp; ring
  have hn := abs_sub_le q (d/N) (d/(N-1))
  rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤d/(N-1)),
    abs_of_nonneg (by positivity : 0≤1/N)] at hn
  exact hn.trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_right hv hE)) le_rfl).trans_eq (by ring))

#print axioms forest_original_density_nominal_to_loopless
end
end JSP960.CriticalQuery.FixedSample
