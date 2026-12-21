module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedResidual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedThird
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_mixed_second_candidate {T : Type*} (A : Finset T)
    (v k l r u w y x c : T→ℝ) (a B D K M N m P Q C : ℝ)
    (ha : 0≤a) (hB : 0≤B) (hD : 0≤D) (hm : 0≤m) (hP : 0≤P)
    (hv : ∀ t∈A,|v t|≤B ∧ |v t-1|≤D) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hK : ∑ t∈A,k t≤K)
    (hl : ∑ t∈A,|l t|≤M) (hr : ∑ t∈A,|r t|≤M)
    (hlo : ∀ t∈A,|l t|≤m) (hro : ∀ t∈A,|r t|≤m)
    (hu : ∑ t∈A,|u t|≤N) (hw : ∑ t∈A,|w t|≤N) (hy : ∑ t∈A,|y t|≤N)
    (hx : ∀ t∈A,|x t|≤P) (hxm : ∑ t∈A,|x t|≤Q) (hc : ∑ t∈A,|c t|≤C) :
    (∑ t∈A,|v t*((1-a*k t)*(l t+r t+u t+w t+y t+c t+(x t)^2)-2*k t*x t)
      -(l t+r t)|) ≤ 2*D*M+2*m*a*B*K+3*B*N+B*(C+P*Q+2*P*K) := by
  let b := fun t=>(1-a*k t)*v t
  let F := fun t=>v t*((1-a*k t)*((x t)^2)-2*k t*x t)
  let F' := fun t=>F t+b t*c t
  have hf := degree_gate_signed_mixed_second_budget A v k x a B P Q K hB hP ha
    (fun t ht=>(hv t ht).1) hk hx hK hxm
  have hb (t : T) (ht : t∈A) : |b t|≤B := by
    rw [show b t=(1-a*k t)*v t by rfl,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hk t ht).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (mul_nonneg ha (hk t ht).1))).trans (hv t ht).1
  have hc' := degree_gate_abs_mixed_product A b c B C hB hb hc
  have hF' : ∑ t∈A,|F' t|≤B*(C+P*Q+2*P*K) := by
    have hs := sum_le_sum (fun t _=>abs_add_le (F t) (b t*c t)) (s:=A)
    rw [sum_add_distrib] at hs
    exact hs.trans ((add_le_add hf hc').trans_eq (by ring))
  have H := degree_gate_signed_mixed_residual A b k v l r u w y F' a B D K M N m _
    ha hB hD hm (fun _ _=>rfl) hk hv hK hl hr hlo hro hu hw hy hF'
  convert H using 1
  apply sum_congr rfl
  intro t _
  congr 1
  dsimp [F',F,b]
  ring

theorem degree_gate_signed_mixed_third_candidate {T : Type*} (A : Finset T)
    (v k l r u w y x t₂ c : T→ℝ) (a B D K M N m P Q P₂ Q₂ C : ℝ)
    (ha : 0≤a) (hB : 0≤B) (hD : 0≤D) (hm : 0≤m) (hP : 0≤P) (hP₂ : 0≤P₂)
    (hv : ∀ t∈A,|v t|≤B ∧ |v t-1|≤D) (hk : ∀ t∈A,0≤k t ∧ a*k t≤1)
    (hK : ∑ t∈A,k t≤K)
    (hl : ∑ t∈A,|l t|≤M) (hr : ∑ t∈A,|r t|≤M)
    (hlo : ∀ t∈A,|l t|≤m) (hro : ∀ t∈A,|r t|≤m)
    (hu : ∑ t∈A,|u t|≤N) (hw : ∑ t∈A,|w t|≤N) (hy : ∑ t∈A,|y t|≤N)
    (hx : ∀ t∈A,|x t|≤P) (hxm : ∑ t∈A,|x t|≤Q)
    (hx₂ : ∀ t∈A,|t₂ t|≤P₂) (hx₂m : ∑ t∈A,|t₂ t|≤Q₂) (hc : ∑ t∈A,|c t|≤C) :
    (∑ t∈A,|v t*((1-a*k t)*(l t+r t+u t+w t+y t+c t+3*x t*t₂ t+(x t)^3)
      -3*k t*(t₂ t+(x t)^2))-(l t+r t)|) ≤
      2*D*M+2*m*a*B*K+3*B*N+B*(C+3*P*Q₂+P^2*Q+3*(P₂+P^2)*K) := by
  let b := fun t=>(1-a*k t)*v t
  let F := fun t=>v t*((1-a*k t)*(c t+3*x t*t₂ t+(x t)^3)-3*k t*(t₂ t+(x t)^2))
  have hF := degree_gate_signed_third_exp_mixed A v k x t₂ c a B P P₂ Q Q₂ C K
    hB hP hP₂ ha (fun t ht=>(hv t ht).1) hk hx hx₂ hxm hx₂m hc hK
  have H := degree_gate_signed_mixed_residual A b k v l r u w y F a B D K M N m _
    ha hB hD hm (fun _ _=>rfl) hk hv hK hl hr hlo hro hu hw hy hF
  convert H using 1
  · apply sum_congr rfl
    intro t _
    congr 1
    dsimp [F,b]
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
