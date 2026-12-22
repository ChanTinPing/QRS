module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedProducts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_third_exp_mixed {T : Type*} (A : Finset T)
    (v k x y z : T→ℝ) (a L P Q M₁ M₂ M₃ K : ℝ)
    (hL : 0≤L) (hP : 0≤P) (hQ : 0≤Q) (ha : 0≤a)
    (hv : ∀ t∈A,|v t|≤L) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hx : ∀ t∈A,|x t|≤P) (hy : ∀ t∈A,|y t|≤Q)
    (h₁ : ∑ t∈A,|x t|≤M₁) (h₂ : ∑ t∈A,|y t|≤M₂)
    (h₃ : ∑ t∈A,|z t|≤M₃) (hkSum : ∑ t∈A,k t≤K) :
    ∑ t∈A, |v t*((1-a*k t)*(z t+3*x t*y t+(x t)^3)-3*k t*(y t+(x t)^2))| ≤
      L*(M₃+3*P*M₂+P^2*M₁+3*(Q+P^2)*K) := by
  have hTerm (t : T) (ht : t∈A) :
      |v t*((1-a*k t)*(z t+3*x t*y t+(x t)^3)-3*k t*(y t+(x t)^2))| ≤
        L*(|z t|+(3*P)*|y t|+P^2*|x t|+(3*(Q+P^2))*k t) := by
    have hkt := hk t ht
    have hAP : 0≤a*k t := mul_nonneg ha hkt.1
    have hP2 := pow_le_pow_left₀ (abs_nonneg (x t)) (hx t ht) 2
    have hA : |z t+3*x t*y t+(x t)^3| ≤ |z t|+(3*P)*|y t|+P^2*|x t| := by
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
      rw [pow_succ (_:ℝ) 2]
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hx t ht) (by positivity)) (abs_nonneg _)) _)
          (mul_le_mul_of_nonneg_right hP2 (abs_nonneg _))
    have hB : |y t+(x t)^2| ≤ Q+P^2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow]
      exact add_le_add (hy t ht) hP2
    have hEa : |(1-a*k t)*(z t+3*x t*y t+(x t)^3)|≤
        |z t|+(3*P)*|y t|+P^2*|x t| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hkt.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hAP])).trans hA
    have hEb : |3*k t*(y t+(x t)^2)|≤(3*(Q+P^2))*k t := by
      have h3k : 0≤3*k t := mul_nonneg (by norm_num) hkt.1
      rw [abs_mul,abs_of_nonneg h3k]
      exact (mul_le_mul_of_nonneg_left hB h3k).trans_eq (by ring)
    have hE := (abs_sub _ _).trans (add_le_add hEa hEb)
    rw [abs_mul]
    exact mul_le_mul (hv t ht) hE (abs_nonneg _) hL
  refine (sum_le_sum hTerm).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hL
  exact add_le_add (add_le_add (add_le_add h₃ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))) (mul_le_mul_of_nonneg_left hkSum (by positivity))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
