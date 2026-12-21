module

public import TrueFourCycleEffectiveRelativeCoreRowRemainder
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- The old parent slot can be absent on the new directed row; in that
branch its new blocked-parent integral is zero and the same identity holds. -/
theorem effective_core_parent_quotient_discrepancy {z Z J J' : ℝ}
    (h₁ : J'<1)
    (hQuot : 1+Z=(1+z)*(1-J)/(1-J')) :
    Z-z=(1+z)*(J'-J)/(1-J') := by
  have hn : 1-J'≠0 := (sub_pos.mpr h₁).ne'
  have h := (eq_div_iff hn).mp hQuot
  apply (eq_div_iff hn).mpr
  linarith only [h]

theorem effective_core_parent_abs_of_stopped {z Z J J' x : ℝ}
    (hx1 : x≤1) (hz : |z|≤x) (h₁ : J'≤1/2)
    (hQuot : 1+Z=(1+z)*(1-J)/(1-J')) :
    |Z-z|≤4*|J'-J| := by
  rw [effective_core_parent_quotient_discrepancy (by linarith) hQuot,
    abs_div,abs_mul,abs_of_nonneg (show 0≤1-J' by linarith)]
  apply (div_le_iff₀ (by linarith : 0<1-J')).mpr
  have h : |1+z|≤2 := (abs_add_le 1 z).trans (by norm_num; linarith)
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤1-J' by linarith)
    (show 0≤4* |J'-J| by positivity)]

theorem effective_core_sibling_product_discrepancy {x y za zb Za Zb : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1)
    (ha : |za|≤x) (hb : |zb|≤x)
    (hA : |Za-za|≤y) (hB : |Zb-zb|≤y) :
    |(1+Za)*(1+Zb)-1|≤3*(x+y) := by
  have hZa := (abs_add_le (Za-za) za).trans (add_le_add hA ha)
  have hZb := (abs_add_le (Zb-zb) zb).trans (add_le_add hB hb)
  rw [sub_add_cancel,add_comm y x] at hZa hZb
  have hZab : |Za*Zb|≤x+y := by
    rw [abs_mul]
    exact (mul_le_mul hZa hZb (abs_nonneg _) (add_nonneg hx hy)).trans
      ((mul_le_mul_of_nonneg_left hxy (add_nonneg hx hy)).trans_eq (mul_one _))
  rw [show (1+Za)*(1+Zb)-1=Za+Zb+Za*Zb by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hZa hZb)) hZab).trans_eq (by ring))

#print axioms effective_core_parent_abs_of_stopped
end
end JSP960.TrueFourCycle

