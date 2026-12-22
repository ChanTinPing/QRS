module

public import CriticalQueryTrueResidualForestChordReroot
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {I : Type*}

/-- Relative probability for a fixed collection of disjoint chord pieces.
No absolute TV error is divided by the rare base probability. -/
theorem forest_chord_disjoint_product_relative (s : Finset I) (p : ℝ)
    (q : I→ℝ) (e : ℝ) (hp : 0<p)
    (hq : ∀ i∈s, |q i-p|≤p*e) :
    |(∏ i∈s,q i)-p^s.card| ≤
      p^s.card*(s.card*e+Real.exp (s.card*e)*(s.card*e)^2) := by
  classical
  let u := fun i=>q i/p-1
  let E := (s.card:ℝ)*e
  have hu : ∀ i∈s,|u i|≤e := by
    intro i hi
    dsimp [u]
    have hd : q i/p-1=(q i-p)/p := by field_simp
    rw [hd,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    simpa only [mul_comm] using hq i hi
  have hU : (∑ i∈s,|u i|)≤E := by
    simpa [E] using sum_le_sum hu
  have h0 : 0≤∑ i∈s,|u i| := sum_nonneg (fun _ _=>abs_nonneg _)
  have hL : |∑ i∈s,u i|≤E := (abs_sum_le_sum_abs _ _).trans hU
  have hT := forest_product_taylor_abs s u
  have hTail : |(∏ i∈s,(1+u i))-1-∑ i∈s,u i|≤Real.exp E*E^2 :=
    hT.trans (mul_le_mul (Real.exp_le_exp.mpr hU) (pow_le_pow_left₀ h0 hU _)
      (sq_nonneg _) (Real.exp_nonneg _))
  have hP : |(∏ i∈s,(1+u i))-1|≤E+Real.exp E*E^2 := by
    calc
      _ = |(∑ i∈s,u i)+((∏ i∈s,(1+u i))-1-∑ i∈s,u i)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hL hTail)
  have hprod : (∏ i∈s,q i)=p^s.card*(∏ i∈s,(1+u i)) := by
    rw [←Finset.prod_const,←Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    dsimp [u]
    field_simp
    ring
  rw [hprod,←mul_sub_one,abs_mul,abs_of_nonneg (pow_nonneg hp.le _)]
  exact mul_le_mul_of_nonneg_left hP (pow_nonneg hp.le _)

end
end JSP960.CriticalQuery.FixedSample
