module

public import CriticalQueryTrueResidualForestActualOriginalDensityDegree
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

theorem forest_anchored_mean_row_bound (H : Finset V) (old new : V→ℝ) (M A c σ E : ℝ)
    (hA : 0<A) (hH : 0<(H.card:ℝ)) (hc : 0≤c)
    (hOld : ∀ x∈H,|old x-M|≤σ) (hErr : ∀ x∈H,|new x-c*old x|≤E)
    (hm : ∑ x∈H,new x=(H.card:ℝ)*A) :
    ∀ x∈H,|new x/A-1|≤2*(E+c*σ)/A := by
  have hb (x : V) (hx : x∈H) : |new x-c*M|≤E+c*σ := by
    rw [show new x-c*M=(new x-c*old x)+c*(old x-M) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hc]
    exact add_le_add (hErr x hx) (mul_le_mul_of_nonneg_left (hOld x hx) hc)
  have hSum : |∑ x∈H,(new x-c*M)|≤(H.card:ℝ)*(E+c*σ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hb)
  rw [sum_sub_distrib,hm,sum_const,nsmul_eq_mul,←mul_sub,abs_mul,abs_of_nonneg hH.le] at hSum
  have hMean : |A-c*M|≤E+c*σ := le_of_mul_le_mul_left hSum hH
  intro x hx
  have ht : |new x-A|≤2*(E+c*σ) := by
    rw [show new x-A=(new x-c*M)-(A-c*M) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hb x hx) hMean).trans_eq (by ring))
  rw [show new x/A-1=(new x-A)/A by field_simp,abs_div,abs_of_pos hA]
  exact div_le_div_of_nonneg_right ht hA.le

end
end JSP960.CriticalQuery.Predictable

