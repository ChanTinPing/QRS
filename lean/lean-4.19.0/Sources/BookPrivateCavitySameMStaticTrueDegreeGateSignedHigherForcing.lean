module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedNonlinearSource
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_add_correction {T : Type*} (A : Finset T)
    (v k c f : T→ℝ) (a B C D : ℝ) (ha : 0≤a) (hB : 0≤B)
    (hv : ∀ t∈A,|v t|≤B) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hc : ∀ t∈A,|c t|≤C) (hf : ∑ t∈A,|f t|≤D) :
    ∑ t∈A,|v t*(1-a*k t)*c t+f t|≤B*(A.card:ℝ)*C+D := by
  have h (t : T) (ht : t∈A) : |v t*(1-a*k t)*c t+f t|≤B*C+|f t| := by
    have hK := hk t ht
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hK.2)]
    have h1 : |v t| *(1-a*k t)≤B :=
      (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (mul_nonneg ha hK.1))).trans (hv t ht)
    exact mul_le_mul h1 (hc t ht) (abs_nonneg _) hB
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact (add_le_add_left hf _).trans_eq (by ring)

theorem degree_gate_signed_second_nonlinear_with_denom {T : Type*} (A : Finset T)
    (v k x c : T→ℝ) (a B P K C : ℝ) (hB : 0≤B) (hP : 0≤P) (ha : 0≤a)
    (hv : ∀ t∈A,|v t|≤B) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hx : ∀ t∈A,|x t|≤P) (hc : ∀ t∈A,|c t|≤C) (hs : ∑ t∈A,k t≤K) :
    ∑ t∈A, |v t*((1-a*k t)*(c t+(x t)^2)-2*k t*x t)|≤
      B*((A.card:ℝ)*(C+P^2)+2*P*K) := by
  let f := fun t=>v t*((1-a*k t)*(x t)^2-2*k t*x t)
  have h := degree_gate_signed_add_correction A v k c f a B C _ ha hB hv hk hc
    (degree_gate_signed_second_source A v k x a B P K hB hP ha hv hk hx hs)
  have heq (t : T) : v t*((1-a*k t)*(c t+(x t)^2)-2*k t*x t)=v t*(1-a*k t)*c t+f t := by
    dsimp [f]
    ring
  simp_rw [heq]
  exact h.trans_eq (by ring)

theorem degree_gate_signed_third_nonlinear_with_denom {T : Type*} (A : Finset T)
    (v k x y c : T→ℝ) (a B P Q K C : ℝ) (hB : 0≤B) (hP : 0≤P) (hQ : 0≤Q) (ha : 0≤a)
    (hv : ∀ t∈A,|v t|≤B) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hx : ∀ t∈A,|x t|≤P) (hy : ∀ t∈A,|y t|≤Q) (hc : ∀ t∈A,|c t|≤C) (hs : ∑ t∈A,k t≤K) :
    ∑ t∈A, |v t*((1-a*k t)*(c t+3*x t*y t+(x t)^3)-3*k t*(y t+(x t)^2))| ≤
      B*((A.card:ℝ)*(C+3*P*Q+P^3)+3*(Q+P^2)*K) := by
  let f := fun t=>v t*((1-a*k t)*(3*x t*y t+(x t)^3)-3*k t*(y t+(x t)^2))
  have h := degree_gate_signed_add_correction A v k c f a B C _ ha hB hv hk hc
    (degree_gate_signed_third_source A v k x y a B P Q K hB hP hQ ha hv hk hx hy hs)
  have heq (t : T) : v t*((1-a*k t)*(c t+3*x t*y t+(x t)^3)-3*k t*(y t+(x t)^2))=
      v t*(1-a*k t)*c t+f t := by
    dsimp [f]
    ring
  simp_rw [heq]
  exact h.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
