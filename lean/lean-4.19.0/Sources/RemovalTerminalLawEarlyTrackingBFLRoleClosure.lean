module

public import RemovalTerminalLawEarlyTrackingBFLRoleChronological
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open scoped BigOperators

theorem bflRole_replace_mean (U V μ κ E r : ℝ)
    (h : |U-μ*V|≤E) (hr : |μ-κ|≤r) :
    |U-κ*V|≤E+r*|V| := by
  rw [show U-κ*V=(U-μ*V)+(μ-κ)*V by ring]
  calc
    _ ≤ |U-μ*V|+|(μ-κ)*V| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add h (mul_le_mul_of_nonneg_right hr (abs_nonneg V))

theorem bflRole_mean_in_corridor {α : Type*} (P : Finset α) (hP : P.Nonempty)
    (X : α→ℝ) (κ r : ℝ) (h : ∀ f∈P, |X f-κ|≤r) :
    |(∑ f∈P,X f)/(P.card:ℝ)-κ|≤r := by
  have hC : (0:ℝ)<(P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  have H : |∑ f∈P,(X f-κ)|≤(P.card:ℝ)*r := by
    calc
      _ ≤ ∑ f∈P,|X f-κ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at H
  rw [show (∑ f∈P,X f)/(P.card:ℝ)-κ =
    ((∑ f∈P,X f)-(P.card:ℝ)*κ)/(P.card:ℝ) by field_simp,
    abs_div,abs_of_pos hC,div_le_iff₀ hC]
  simpa only [mul_comm r (P.card:ℝ)] using H

theorem bflRole_sum_bounded {α : Type*} (P : Finset α)
    (U V E : α→ℝ) (κ : ℝ) (h : ∀ x∈P, |U x-κ*V x|≤E x) :
    |(∑ x∈P,U x)-κ*(∑ x∈P,V x)|≤∑ x∈P,E x := by
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

end JSP960.RemovalTerminalLaw
