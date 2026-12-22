module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedThird
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_first_source {T : Type*} (A : Finset T) (v k : T→ℝ)
    (P K : ℝ) (hP : 0≤P) (hv : ∀ t∈A,|v t|≤P)
    (hk : ∀ t∈A,0≤k t) (hs : ∑ t∈A,k t≤K) :
    ∑ t∈A, |v t*k t|≤P*K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hP)
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [abs_mul,abs_of_nonneg (hk t ht)]
  exact mul_le_mul_of_nonneg_right (hv t ht) (hk t ht)

theorem degree_gate_signed_second_source {T : Type*} (A : Finset T)
    (v k x : T→ℝ) (a L P K : ℝ) (hL : 0≤L) (hP : 0≤P) (ha : 0≤a)
    (hv : ∀ t∈A,|v t|≤L) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hx : ∀ t∈A,|x t|≤P) (hs : ∑ t∈A,k t≤K) :
    ∑ t∈A, |v t*((1-a*k t)*(x t)^2-2*k t*x t)|≤L*((A.card:ℝ)*P^2+2*P*K) := by
  have hPt (t : T) (ht : t∈A) :
      |v t*((1-a*k t)*(x t)^2-2*k t*x t)|≤L*(P^2+(2*P)*k t) := by
    obtain ⟨h₀,h₁⟩ := hk t ht
    have hw : (1-a*k t)≤1 := by linarith [mul_nonneg ha h₀]
    have hX := pow_le_pow_left₀ (abs_nonneg (x t)) (hx t ht) 2
    have hPart₁ : |(1-a*k t)*(x t)^2|≤P^2 := by
      rw [abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact (mul_le_of_le_one_left (by positivity) hw).trans hX
    have hPart₂ : |2*k t*x t|≤(2*P)*k t := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*k t)]
      exact (mul_le_mul_of_nonneg_left (hx t ht) (by positivity)).trans_eq (by ring)
    rw [abs_mul]
    exact mul_le_mul (hv t ht) ((abs_sub _ _).trans (add_le_add hPart₁ hPart₂)) (abs_nonneg _) hL
  refine (sum_le_sum hPt).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _) hL

theorem degree_gate_signed_third_source {T : Type*} (A : Finset T)
    (v k x y : T→ℝ) (a L P Q K : ℝ)
    (hL : 0≤L) (hP : 0≤P) (hQ : 0≤Q) (ha : 0≤a)
    (hv : ∀ t∈A,|v t|≤L) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hx : ∀ t∈A,|x t|≤P) (hy : ∀ t∈A,|y t|≤Q) (hs : ∑ t∈A,k t≤K) :
    ∑ t∈A, |v t*((1-a*k t)*(3*x t*y t+(x t)^3)-3*k t*(y t+(x t)^2))| ≤
      L*((A.card:ℝ)*(3*P*Q+P^3)+3*(Q+P^2)*K) := by
  have hX : ∑ t∈A,|x t|≤(A.card:ℝ)*P := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hx
  have hY : ∑ t∈A,|y t|≤(A.card:ℝ)*Q := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hy
  have H := degree_gate_signed_third_exp_mixed A v k x y (fun _=>0) a L P Q
    ((A.card:ℝ)*P) ((A.card:ℝ)*Q) 0 K hL hP hQ ha hv hk hx hy hX hY (by simp) hs
  simp only [zero_add] at H
  exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
