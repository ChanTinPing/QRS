module

public import CriticalQueryTrueResidualForestNativeRingCalibration
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_geom_linear_finite (z : ℝ) (hz : 0≤z) (hz1 : z<1) (M : ℕ) :
    (∑ j∈range M,((j:ℝ)+1)*z^j)≤1/(1-z)^2 := by
  have ha : 0<1-z := sub_pos.mpr hz1
  have hg (L : ℕ) : (∑ j∈range L,z^j)≤1/(1-z) := by
    have ha' : 0<1-z := sub_pos.mpr hz1
    induction L with
    | zero => simp only [sum_range_zero]; positivity
    | succ L ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ',←mul_sum,pow_zero]
      calc
        _ ≤ z*(1/(1-z))+1 := add_le_add_left (mul_le_mul_of_nonneg_left ih hz) _
        _ = _ := by field_simp; ring
  induction M with
  | zero => simp; positivity
  | succ M ih =>
    rw [sum_range_succ']
    have h (j : ℕ) : (((j+1:ℕ):ℝ)+1)*z^(j+1)=
        z*(((j:ℝ)+1)*z^j)+z^(j+1) := by rw [pow_succ',Nat.cast_add,Nat.cast_one]; ring
    simp_rw [h,sum_add_distrib,←mul_sum]
    norm_num
    have hG : (∑ j∈range M,z^(j+1))+1≤1/(1-z) := by
      have hG := hg (M+1)
      rw [sum_range_succ',pow_zero] at hG
      exact hG
    calc
      _ = z*(∑ j∈range M,((j:ℝ)+1)*z^j)+((∑ j∈range M,z^(j+1))+1) := by ring
      _ ≤ z*(1/(1-z)^2)+1/(1-z) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hz) hG
      _ = _ := by field_simp; ring

theorem forest_pow_relative_lipschitz (a b z : ℝ) (ha : 0≤a) (hb : 0≤b)
    (haz : a≤z) (hbz : b≤z) (j : ℕ) :
    |a^(j+1)-b^(j+1)|≤((j:ℝ)+1)*|a-b| *z^j := by
  have hz := ha.trans haz
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a^(j+1+1)-b^(j+1+1)=a*(a^(j+1)-b^(j+1))+(a-b)*b^(j+1) by
      rw [pow_succ' a (j+1),pow_succ' b (j+1)]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul a,abs_of_nonneg ha,abs_mul (a-b),abs_of_nonneg (pow_nonneg hb _)]
    have hA := mul_le_mul haz ih (abs_nonneg _) hz
    have hB := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbz (j+1)) (abs_nonneg (a-b))
    refine (add_le_add hA hB).trans_eq ?_
    rw [pow_succ' z, Nat.cast_succ]
    ring

theorem forest_cycle_intensity_total_budget (C : ℕ→ℝ) (a b z E Z : ℝ)
    (ha : 0≤a) (hb : 0≤b) (haz : a≤z) (hbz : b≤z)
    (hz1 : z<1) (hE : 0≤E) (hZ : 0≤Z)
    (I : Finset ℕ) (M : ℕ) (hI : I⊆range M)
    (hC : ∀ j∈I,|C (j+1)-a^(j+1)|≤(E+Z*((j:ℝ)+1)^2)*z^(j+1)) :
    (∑ j∈I,|C (j+1)-b^(j+1)| / ((j:ℝ)+1))≤
      (E+|a-b|)/(1-z)+Z/(1-z)^2 := by
  have hz := ha.trans haz
  have hf : ∀ j∈I,|C (j+1)-b^(j+1)| / ((j:ℝ)+1)≤
      (E+|a-b|)*z^j+Z*(((j:ℝ)+1)*z^j) := by
    intro j hj
    have hj1 : (1:ℝ)≤(j:ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hj0 : 0<(j:ℝ)+1 := by positivity
    apply (div_le_iff₀ hj0).mpr
    have he := (hC j hj).trans (mul_le_mul_of_nonneg_left
      (show z^(j+1)≤z^j from pow_le_pow_of_le_one hz hz1.le (by omega)) (by positivity))
    have hd := forest_pow_relative_lipschitz a b z ha hb haz hbz j
    rw [show C (j+1)-b^(j+1)=(C (j+1)-a^(j+1))+(a^(j+1)-b^(j+1)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add he hd).trans ?_)
    have hh : E*z^j≤E*z^j*((j:ℝ)+1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj1 (show 0≤E*z^j by positivity)
    nlinarith only [hh]
  have ha' : 0<1-z := sub_pos.mpr hz1
  have hGeom (L : ℕ) : (∑ j∈range L,z^j)≤1/(1-z) := by
    induction L with
    | zero => simpa only [sum_range_zero] using (div_nonneg zero_le_one ha'.le : 0≤1/(1-z))
    | succ L ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ',←mul_sum,pow_zero]
      refine (add_le_add_left (mul_le_mul_of_nonneg_left ih hz) _).trans_eq ?_
      field_simp [ha'.ne']
      ring
  calc
    _ ≤ ∑ j∈I,((E+|a-b|)*z^j+Z*(((j:ℝ)+1)*z^j)) := sum_le_sum hf
    _ ≤ ∑ j∈range M,((E+|a-b|)*z^j+Z*(((j:ℝ)+1)*z^j)) :=
      sum_le_sum_of_subset_of_nonneg hI (fun _ _ _=>by positivity)
    _ ≤ _ := by
      simp only [sum_add_distrib,←mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (hGeom M) (show 0≤E+|a-b| by positivity)
      have h2 := mul_le_mul_of_nonneg_left (forest_geom_linear_finite z hz hz1 M) hZ
      simpa only [mul_one_div] using add_le_add h1 h2

#print axioms forest_cycle_intensity_total_budget
#print axioms forest_geom_linear_finite
#print axioms forest_pow_relative_lipschitz
end
end JSP960.CriticalQuery.FixedSample
