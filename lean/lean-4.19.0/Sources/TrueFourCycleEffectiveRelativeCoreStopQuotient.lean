module

public import TrueFourCycleEffectiveRelativeCoreParent
@[expose] public section

namespace JSP960.TrueFourCycle

/-- Stop on the relative ordinary and omitted values, not on the
blocked-parent denominator.  The latter then has slack quantitatively. -/
theorem effective_core_parent_denominator_of_relative_stop {z Z J J' : ℝ}
    (hz : |z|≤1/8) (hZ : |Z-z|≤1/8) (hJ : J≤1/4) (hJ' : J'<1)
    (h : 1+Z=(1+z)*(1-J)/(1-J')) : J'≤1/2 := by
  have hbase : (7:ℝ)/8≤1+z := by
    linarith only [(abs_le.mp hz).1]
  have hden : 0<1-J' := by linarith only [hJ']
  have hEq := (eq_div_iff hden.ne').mp h
  have hprod : (21:ℝ)/32≤(1+z)*(1-J) := by
    calc
      (21:ℝ)/32 = (7/8)*(3/4) := by norm_num
      _ ≤ (1+z)*(1-J) :=
        mul_le_mul hbase (by linarith only [hJ]) (by norm_num) (by linarith only [hbase])
  have hUpper : 1+Z≤(5:ℝ)/4 := by
    linarith only [(abs_le.mp hz).2,(abs_le.mp hZ).2]
  have hmul := mul_le_mul_of_nonneg_right hUpper hden.le
  linarith only [hprod,hEq,hmul]

#print axioms effective_core_parent_denominator_of_relative_stop
end JSP960.TrueFourCycle
