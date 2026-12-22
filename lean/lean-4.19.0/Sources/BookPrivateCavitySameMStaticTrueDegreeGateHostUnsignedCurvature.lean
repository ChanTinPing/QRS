module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootPhysicalWindow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootWeightedClosure
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section

theorem degree_gate_root_jet_mixed_second_abs {T : Type*} (A : Finset T)
    (Z : T→DegreeGateParameterJet) (k : T→ℝ) (s a Ξ m M₁ M₂ K : ℝ)
    (ha : 0≤a) (hΞ : 0≤Ξ) (hm : 0≤m)
    (hk : ∀ τ∈A,0≤k τ ∧ a*k τ≤1) (hK : ∑ τ∈A,k τ≤K)
    (hBase : ∀ τ∈A,Real.exp ((Z τ).v a)≤Ξ)
    (hOrd : ∀ τ∈A,|(Z τ).d a|≤m)
    (hM₁ : ∑ τ∈A,|(Z τ).d a|≤M₁) (hM₂ : ∑ τ∈A,|(Z τ).dd a|≤M₂) :
    (∑ τ∈A,|(degreeGateSignedRootJet (k τ) s (Z τ)).dd a|)≤
      Real.exp (-s)*(Ξ*(M₂+m*M₁+2*m*K)) := by
  let B := Real.exp (-s)*Ξ
  have hB : 0≤B := by dsimp [B]; positivity
  have hOne (τ : T) (ht : τ∈A) : |1-a*k τ|≤1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hk τ ht).2)]
    exact sub_le_self _ (mul_nonneg ha (hk τ ht).1)
  have hSq (τ : T) (ht : τ∈A) : |(Z τ).d a|^2≤m*|(Z τ).d a| := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hOrd τ ht) (abs_nonneg _)
  have hPay (τ : T) (ht : τ∈A) :
      |(degreeGateSignedRootJet (k τ) s (Z τ)).dd a|≤
        B*(|(Z τ).dd a|+m*|(Z τ).d a|+2*m*k τ) := by
    rw [degree_gate_signed_root_jet_second,abs_mul,abs_of_nonneg (Real.exp_nonneg _),Real.exp_add]
    have h1 (x : ℝ) : |(1-a*k τ)*x|≤|x| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hOne τ ht) (abs_nonneg _)).trans_eq (one_mul _)
    have h2 : |2*k τ*(Z τ).d a|≤2*m*k τ := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg two_pos.le (hk τ ht).1 : 0≤(2:ℝ)*k τ)]
      calc
        _ ≤ (2*k τ)*m := mul_le_mul_of_nonneg_left (hOrd τ ht) (mul_nonneg two_pos.le (hk τ ht).1)
        _ = _ := by ring
    have h3 : |(Z τ).dd a+((Z τ).d a)^2|≤|(Z τ).dd a|+m*|(Z τ).d a| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow]
      exact add_le_add_right (hSq τ ht) _
    have h4 := (abs_sub _ _).trans (add_le_add ((h1 _).trans h3) h2)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hBase τ ht) (Real.exp_nonneg _))
      h4 (abs_nonneg _) hB
  have h0 := sum_le_sum hPay
  rw [←mul_sum] at h0
  refine h0.trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add hM₂ (mul_le_mul_of_nonneg_left hM₁ hm))
    (mul_le_mul_of_nonneg_left hK (by positivity))) hB).trans_eq (by dsimp [B]; ring)

end
end JSP960.BookPrivateCavity
