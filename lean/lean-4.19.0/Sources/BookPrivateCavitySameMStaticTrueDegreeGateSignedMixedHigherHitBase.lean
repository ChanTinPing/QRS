module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherResidual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedProfiles
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_second_exp_mixed {T : Type*} (A : Finset T)
    (v k x y : T→ℝ) (a L P M₁ M₂ K : ℝ)
    (hL : 0≤L) (hP : 0≤P) (ha : 0≤a)
    (hv : ∀ t∈A,|v t|≤L) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hx : ∀ t∈A,|x t|≤P)
    (h₁ : ∑ t∈A,|x t|≤M₁) (h₂ : ∑ t∈A,|y t|≤M₂) (hkSum : ∑ t∈A,k t≤K) :
    ∑ t∈A, |v t*((1-a*k t)*(y t+(x t)^2)-2*k t*x t)| ≤
      L*(M₂+P*M₁+2*P*K) := by
  let b := fun t=>v t*(1-a*k t)
  let F := fun t=>v t*((1-a*k t)*(x t)^2-2*k t*x t)
  have hb (t : T) (ht : t∈A) : |b t|≤L := by
    rw [show b t=v t*(1-a*k t) by rfl,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hk t ht).2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (mul_nonneg ha (hk t ht).1))).trans (hv t ht)
  have hF := degree_gate_signed_mixed_second_budget A v k x a L P M₁ K hL hP ha hv hk hx hkSum h₁
  have hY := degree_gate_abs_mixed_product A b y L M₂ hL hb h₂
  have he (t : T) : v t*((1-a*k t)*(y t+(x t)^2)-2*k t*x t)=b t*y t+F t := by
    dsimp [b,F]; ring
  simp_rw [he]
  exact (JSP960.BookPrivateCavity.degree_gate_finite_sum_abs_add A _ F hY hF).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
