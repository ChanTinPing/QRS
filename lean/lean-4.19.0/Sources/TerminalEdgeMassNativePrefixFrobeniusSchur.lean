module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section

theorem degree_gate_frobenius_schur {α β γ : Type*}
    (R : Finset α) (S : Finset β) (T : Finset γ)
    (A : α→β→ℝ) (F : β→γ→ℝ) (r c : ℝ) (hr : 0≤r)
    (hR : ∀ x∈R,(∑ y∈S,|A x y|)≤r)
    (hC : ∀ y∈S,(∑ x∈R,|A x y|)≤c) :
    (∑ x∈R,∑ t∈T,(∑ y∈S,A x y*F y t)^2)≤
      (r*c)*(∑ y∈S,∑ t∈T,(F y t)^2) := by
  have hP (x : α) (hx : x∈R) (t : γ) :
      (∑ y∈S,A x y*F y t)^2≤r*(∑ y∈S,|A x y| *(F y t)^2) := by
    have H := sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r:=fun y=>A x y*F y t) (f:=fun y=>|A x y|) (g:=fun y=>|A x y| *(F y t)^2)
      (fun y _=>abs_nonneg (A x y)) (fun y _=>mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun y _=>le_of_eq (by rw [mul_pow,←mul_assoc,←pow_two,sq_abs]))
    exact H.trans (mul_le_mul_of_nonneg_right (hR x hx)
      (sum_nonneg fun _ _=>mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hD (x : α) (y : β) :
      (∑ t∈T,|A x y| *(F y t)^2)=|A x y| *(∑ t∈T,(F y t)^2) := by rw [mul_sum]
  calc
    _ ≤ ∑ x∈R,∑ t∈T,r*(∑ y∈S,|A x y| *(F y t)^2) :=
      sum_le_sum (fun x hx=>sum_le_sum (fun t _=>hP x hx t))
    _ = r*(∑ y∈S,(∑ x∈R,|A x y|)*(∑ t∈T,(F y t)^2)) := by
      simp only [←mul_sum]
      congr 1
      have hE (x : α) : (∑ t∈T,∑ y∈S,|A x y| *(F y t)^2)=
          ∑ y∈S,|A x y| *(∑ t∈T,(F y t)^2) := by rw [sum_comm]; exact sum_congr rfl fun y _=>hD x y
      simp_rw [hE]
      rw [sum_comm]
      simp only [sum_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hr
      rw [mul_sum]
      exact sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_right (hC y hy) (sum_nonneg fun _ _=>sq_nonneg _))

#print axioms degree_gate_frobenius_schur
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
