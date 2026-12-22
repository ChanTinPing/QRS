module

public import CriticalQueryTrueResidualForestNativeRingIntensity
public import CriticalQueryTrueResidualForestNativeRingRetainedLong
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_cycle_geometric_sum (z : ℝ) (hz : 0≤z) (hz1 : z<1) (L : ℕ) :
    (∑ j∈range L,z^j)≤1/(1-z) := by
  have ha' : 0<1-z := sub_pos.mpr hz1
  induction L with
  | zero => simpa only [sum_range_zero] using (div_nonneg zero_le_one ha'.le : 0≤1/(1-z))
  | succ L ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ',←mul_sum,pow_zero]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih hz) _).trans_eq ?_
    field_simp [ha'.ne']
    ring

theorem forest_shifted_ring_decay (I : Finset ℕ) (M : ℕ)
    (hI : I⊆range M) (hMin : ∀ j∈I,5≤j) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ<1) :
    (∑ j∈I,Real.sqrt (δ^(j+1-6)))≤1/(1-Real.sqrt δ) := by
  let u := Real.sqrt δ
  have hu : 0≤u := Real.sqrt_nonneg _
  have hu1 : u<1 := by
    dsimp only [u]; rw [←Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hδ hδ1
  have hr (j : ℕ) : Real.sqrt (δ^j)=u^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg hδ _),ih]
  simp_rw [hr]
  let E := I.image (fun j=>j-5)
  have e : (∑ i∈E,u^i)=∑ j∈I,u^(j+1-6) := by
    unfold E
    rw [sum_image (fun x hx y hy h=>by have hx' := hMin x hx; have hy' := hMin y hy; omega)]
    apply sum_congr rfl
    intro j hj
    rw [show j+1-6=j-5 by omega]
  rw [←e]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>pow_nonneg hu _)).trans
    (forest_cycle_geometric_sum u hu hu1 M)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have h := mem_range.mp (hI hj)
  exact mem_range.mpr (by omega)

theorem forest_cycle_decaying_intensity_total_budget (C : ℕ→ℝ) (a b z δ E Z : ℝ)
    (ha : 0≤a) (hb : 0≤b) (haz : a≤z) (hbz : b≤z)
    (hz1 : z<1) (hδ : 0≤δ) (hδ1 : δ<1) (hE : 0≤E) (hZ : 0≤Z)
    (I : Finset ℕ) (M : ℕ) (hI : I⊆range M) (hMin : ∀ j∈I,5≤j)
    (hC : ∀ j∈I,|C (j+1)-a^(j+1)|≤
      (Real.sqrt (δ^(j+1-6))*E+Z*((j:ℝ)+1)^2)*z^(j+1)) :
    (∑ j∈I,|C (j+1)-b^(j+1)| / ((j:ℝ)+1))≤
      E/(1-Real.sqrt δ)+|a-b| /(1-z)+Z/(1-z)^2 := by
  have hz := ha.trans haz
  have hf : ∀ j∈I,|C (j+1)-b^(j+1)| / ((j:ℝ)+1)≤
      Real.sqrt (δ^(j+1-6))*E+|a-b| *z^j+Z*(((j:ℝ)+1)*z^j) := by
    intro j hj
    have hj1 : (1:ℝ)≤(j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hj0 : 0<(j:ℝ)+1 := by positivity
    apply (div_le_iff₀ hj0).mpr
    have he := (hC j hj).trans (mul_le_mul_of_nonneg_left
      (show z^(j+1)≤z^j from pow_le_pow_of_le_one hz hz1.le (by omega)) (by positivity))
    have hd := forest_pow_relative_lipschitz a b z ha hb haz hbz j
    rw [show C (j+1)-b^(j+1)=(C (j+1)-a^(j+1))+(a^(j+1)-b^(j+1)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add he hd).trans ?_)
    have hM : Real.sqrt (δ^(j+1-6))*E*z^j≤Real.sqrt (δ^(j+1-6))*E := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hz hz1.le)
        (show 0≤Real.sqrt (δ^(j+1-6))*E by positivity)
    have hh : Real.sqrt (δ^(j+1-6))*E≤Real.sqrt (δ^(j+1-6))*E*((j:ℝ)+1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj1
        (show 0≤Real.sqrt (δ^(j+1-6))*E by positivity)
    nlinarith only [hM,hh]
  refine (sum_le_sum hf).trans ?_
  simp only [sum_add_distrib,←sum_mul,←mul_sum]
  have h1 := mul_le_mul_of_nonneg_right (forest_shifted_ring_decay I M hI hMin δ hδ hδ1) hE
  have h2 := mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hI (fun j _ _=>pow_nonneg hz j)).trans
      (forest_cycle_geometric_sum z hz hz1 M)) (abs_nonneg (a-b))
  have h3 := mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hI (fun j _ _=>show 0≤((j:ℝ)+1)*z^j by positivity)).trans
      (forest_geom_linear_finite z hz hz1 M)) hZ
  simpa only [mul_one_div,one_div_mul_eq_div] using add_le_add (add_le_add h1 h2) h3

#print axioms forest_cycle_decaying_intensity_total_budget
end
end JSP960.CriticalQuery.FixedSample
