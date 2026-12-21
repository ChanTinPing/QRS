module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedThird
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_abs_mixed_product {T : Type*} (A : Finset T)
    (x y : T→ℝ) (M Q : ℝ) (hM : 0≤M)
    (hx : ∀ t∈A,|x t|≤M) (hy : ∑ t∈A,|y t|≤Q) :
    ∑ t∈A,|x t*y t|≤M*Q := by
  have hPt (t : T) (ht : t∈A) : |x t*y t|≤M*|y t| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hx t ht) (abs_nonneg _)
  exact (sum_le_sum hPt).trans (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hy hM)

theorem degree_gate_signed_mixed_second_budget {T : Type*} (A : Finset T) (v k x : T→ℝ)
    (a L P M K : ℝ) (hL : 0≤L) (hP : 0≤P) (ha : 0≤a)
    (hv : ∀ t∈A,|v t|≤L) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hx : ∀ t∈A,|x t|≤P) (hs : ∑ t∈A,k t≤K) (hm : ∑ t∈A,|x t|≤M) :
    ∑ t∈A,|v t*((1-a*k t)*(x t)^2-2*k t*x t)| ≤ L*(P*M+2*P*K) := by
  have hPt (t : T) (ht : t∈A) :
      |v t*((1-a*k t)*(x t)^2-2*k t*x t)|≤L*(P*|x t|+(2*P)*k t) := by
    have hg : 0≤k t := (hk t ht).1
    have hW : 1-a*k t≤1 := sub_le_self _ (mul_nonneg ha hg)
    rw [abs_mul]
    refine mul_le_mul (hv t ht) ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hL
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hk t ht).2),abs_pow]
      exact (mul_le_of_le_one_left (by positivity) hW).trans (by rw [pow_two]; gcongr; exact hx t ht)
    · rw [abs_mul,abs_of_nonneg (show 0≤2*k t by positivity)]
      exact (mul_le_mul_of_nonneg_left (hx t ht) (show 0≤2*k t by positivity)).trans_eq (by ring)
  refine (sum_le_sum hPt).trans ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hm hP) (mul_le_mul_of_nonneg_left hs (by positivity))) hL

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
