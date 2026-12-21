module

public import BookPrivateCavitySameMC4BiasAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V]

noncomputable def centeredDegreeApply (A : V→V→Bool) (p D : ℝ) (z : V) : ℝ :=
  ∑ x,(edgeWeight A x z-p)*degreeDelta A D x

theorem centeredDegreeApply_eq (A : V→V→Bool) (p D : ℝ)
    (hD : (∑ x,degreeDelta A D x)=0) (z : V) :
    centeredDegreeApply A p D z=degreeApply A D z := by
  unfold centeredDegreeApply degreeApply
  simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hD,mul_zero,sub_zero]

theorem degreeQuad_spectral (A : V→V→Bool) (D L : ℝ) (hS : ∀ x y,A x y=A y x)
    (hL : 0≤L) (h : (∑ z,(degreeApply A D z)^2) ≤ L^2*(∑ z,(degreeDelta A D z)^2)) :
    |degreeQuad A D|≤L*(∑ z,(degreeDelta A D z)^2) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (degreeDelta A D) (degreeApply A D)
  rw [degreeApply_centered_cov A D hS] at hc
  let Vd := ∑ z,(degreeDelta A D z)^2
  have hV : 0≤Vd := Finset.sum_nonneg fun z _ => sq_nonneg _
  have hn : 0≤L*Vd := mul_nonneg hL hV
  rw [← abs_of_nonneg hn]
  apply sq_le_sq.mp
  have h' := hc.trans (mul_le_mul_of_nonneg_left h hV)
  change (degreeQuad A D)^2≤Vd*(L^2*Vd) at h'
  nlinarith only [h']

theorem degreeApplySq_sum (A : V→V→Bool) (D : ℝ) :
    (∑ z,degreeApplySq A D z)=∑ x,observedDegree A x*(degreeDelta A D x)^2 := by
  unfold degreeApplySq
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul]
  rfl

theorem degreeRemainder_spectral (A : V→V→Bool) (D L Δ : ℝ)
    (hΔ : ∀ z,observedDegree A z≤Δ)
    (h : (∑ z,(degreeApply A D z)^2) ≤ L^2*(∑ z,(degreeDelta A D z)^2)) :
    |degreeRemainder A D|≤(L^2+Δ)*(∑ z,(degreeDelta A D z)^2)/2 := by
  unfold degreeRemainder
  rw [Finset.sum_sub_distrib,degreeApplySq_sum,abs_div,show |(2:ℝ)|=2 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hV : (∑ x,observedDegree A x*(degreeDelta A D x)^2)≤Δ*(∑ x,(degreeDelta A D x)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hΔ x) (sq_nonneg _)
  have hA : 0≤∑ x,observedDegree A x*(degreeDelta A D x)^2 := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (sq_nonneg _)
    unfold observedDegree
    refine Finset.sum_nonneg fun z _ => ?_
    split <;> norm_num
  have hB : 0≤∑ x,(degreeApply A D x)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_le]
  constructor <;> nlinarith only [hA,hB,hV,h]

theorem centeredDegree_spectral_pair (A : V→V→Bool) (p D L Δ : ℝ) (hS : ∀ x y,A x y=A y x)
    (hD : (∑ x,degreeDelta A D x)=0) (hL : 0≤L) (hΔ : ∀ z,observedDegree A z≤Δ)
    (h : (∑ z,(centeredDegreeApply A p D z)^2) ≤ L^2*(∑ z,(degreeDelta A D z)^2)) :
    |degreeQuad A D|≤L*(∑ z,(degreeDelta A D z)^2) ∧
      |degreeRemainder A D|≤(L^2+Δ)*(∑ z,(degreeDelta A D z)^2)/2 := by
  simp_rw [centeredDegreeApply_eq A p D hD] at h
  exact ⟨degreeQuad_spectral A D L hS hL h,degreeRemainder_spectral A D L Δ hΔ h⟩

end JSP960.BookPrivateCavity.SameM
