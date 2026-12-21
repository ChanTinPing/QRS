module

public import TrueFourCycleIndependentOffFreshNativeLongHomogeneous
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

/-- The actual native long roster, at a fixed root or same entrance
mode, after keeping only j0 ≤ m < J and 0 ≤ j < K. Only the
host relative count and pointwise native price remain as inputs.
The leading bound is obtained from the signed clock kernel. -/
theorem off_fresh_native_long_family_from_host_counts
    {Z : Type*} (roster : ℕ→ℕ→ℕ→Finset Z) (coef : Z→ℝ)
    (h c P η γ B : ℝ) (hh : 0<h) (hc : 0≤c) (hP : 0≤P) (hη : 0≤η) (hγ : 0≤γ)
    (K J j0 : ℕ) (hCut : j0≤J)
    (hS : 0≤h*degreeGatePriorityPrimitive h 1) (hQ : 0≤degreeGateModelQ h 1)
    (hShort : ∀ u∈Icc 0 (h*degreeGatePriorityPrimitive h 1),|offFreshArmTaylor j0 u|≤P) :
    let S := h*degreeGatePriorityPrimitive h 1
    let dA := (1/2:ℝ)^J*Real.exp (4*S)
    let dT := (1/2:ℝ)^K*Real.exp (4*S)
    let w := fun j m i => degreeGateModelQ h 1*degreeGateForkMass h i (m-i) (j+1) 1
    let cnt := fun j m : ℕ => c*(2:ℝ)^j*h^(j+1+m)
    (∀ j∈range K,∀ m∈Finset.Ico j0 J,∀ i∈range (m+1), 0≤w j m i) →
    (∀ j∈range K,∀ m∈Finset.Ico j0 J,∀ i∈range (m+1),
      |((roster j m i).card:ℝ)-cnt j m|≤γ*cnt j m) →
    (∀ j∈range K,∀ m∈Finset.Ico j0 J,∀ i∈range (m+1),∀ z∈roster j m i,
      |coef z-(-1:ℝ)^(j+1+m)*w j m i|≤η*w j m i) →
    (∑ j∈range K,∑ m∈Finset.Ico j0 J,∑ i∈range (m+1),w j m i*cnt j m)≤B →
    |∑ j∈range K,∑ m∈Finset.Ico j0 J,∑ i∈range (m+1),∑ z∈roster j m i,coef z|≤
      c*degreeGateModelQ h 1*((1+P)/2+dA/2+S*dT*(1+dA+P))+(γ+η*(1+γ))*B := by
  intro S dA dT w cnt hW hCount hPrice hB
  let F j m i := ∑ z∈roster j m i,coef z
  let H j m i := (-1:ℝ)^(j+1+m)*w j m i*cnt j m
  let R j m i := F j m i-H j m i
  let sum (x : ℕ→ℕ→ℕ→ℝ) := ∑ j∈range K,∑ m∈Finset.Ico j0 J,∑ i∈range (m+1),x j m i
  have hSum : sum F = sum H + sum R := by
    unfold sum
    simp_rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro i _
    unfold R
    ring
  have hE j hj m hm i hi : |R j m i|≤w j m i*cnt j m*(γ+η*(1+γ)) :=
    off_fresh_long_signed_payment (roster j m i) coef ((-1:ℝ)^(j+1+m))
      (w j m i) (cnt j m) η γ (by simp [abs_pow]) (hW j hj m hm i hi) hη
      (hCount j hj m hm i hi) (hPrice j hj m hm i hi)
  have hR : |sum R|≤(γ+η*(1+γ))*B := by
    unfold sum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hNested :
      (∑ j∈range K,|∑ m∈Finset.Ico j0 J,∑ i∈range (m+1),R j m i|)≤
      ∑ j∈range K,∑ m∈Finset.Ico j0 J,∑ i∈range (m+1),w j m i*cnt j m*(γ+η*(1+γ)) := by
      apply Finset.sum_le_sum
      intro j hj
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro m hm
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (hE j hj m hm))
    refine hNested.trans ?_
    simp_rw [←Finset.sum_mul]
    rw [mul_comm (γ+η*(1+γ)) B]
    simp_rw [←Finset.sum_mul] at hB
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  let g j m i := (2:ℝ)^j*h^(j+1+m) *
    offFreshSectorHomogeneous h (j+1+i) (j+1+(m-i)) (j+1)
  have hg j m i (hi : i∈range (m+1)) : H j m i=c*g j m i := by
    have hi' : i≤m := by have hv := Finset.mem_range.mp hi; omega
    unfold H w cnt g offFreshSectorHomogeneous
    rw [show j+1+i-(j+1)=i by omega,show j+1+(m-i)-(j+1)=m-i by omega,
      show j+1+i+(m-i)=j+1+m by omega]
    ring
  have hLeading :
      sum H=c*((∑ j∈range K,∑ m∈range J,∑ i∈range (m+1),g j m i) -
        (∑ j∈range K,∑ m∈range j0,∑ i∈range (m+1),g j m i)) := by
    unfold sum
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←mul_sub,←Finset.sum_Ico_eq_sub _ hCut,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi=>hg j m i hi)
  change |sum F|≤_
  rw [hSum]
  refine (abs_add_le _ _).trans (add_le_add ?_ hR)
  rw [hLeading,abs_mul,abs_of_nonneg hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (off_fresh_native_nonempty_homogeneous_long
    h P hh hP K J j0 hS hQ hShort) hc

#print axioms off_fresh_native_long_family_from_host_counts
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
