module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedCancellationAlgebra
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherHitBase
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedProducts
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- Root strike is affine. It multiplies the normalized resource survival
rather than entering the omitted-parent candidates. -/
def degreeGateSignedRootJet (k s : ℝ) (Z : DegreeGateParameterJet) : DegreeGateParameterJet :=
  (DegreeGateParameterJet.const (Real.exp (-s))).mul (degreeGateParameterAffineExp k Z)

theorem degree_gate_signed_root_jet_wellFormed (k s : ℝ) (Z : DegreeGateParameterJet) (U : Set ℝ)
    (hZ : Z.WellFormed U) : (degreeGateSignedRootJet k s Z).WellFormed U := by
  unfold degreeGateSignedRootJet degreeGateParameterAffineExp
  exact DegreeGateParameterJet.mul_wellFormed _ _ _ (DegreeGateParameterJet.const_wellFormed _ _)
    (DegreeGateParameterJet.mul_wellFormed _ _ _ (DegreeGateParameterJet.affine_wellFormed _ _ _)
      (DegreeGateParameterJet.exp_wellFormed _ _ hZ))

theorem degree_gate_signed_root_jet_second (k s a : ℝ) (Z : DegreeGateParameterJet) :
    (degreeGateSignedRootJet k s Z).dd a =
      Real.exp (-s+Z.v a)*((1-a*k)*(Z.dd a+(Z.d a)^2)-2*k*Z.d a) := by
  simp only [degreeGateSignedRootJet,DegreeGateParameterJet.const,DegreeGateParameterJet.mul,
    zero_mul,mul_zero,zero_add,add_zero,degree_gate_parameter_affineExp_second,Real.exp_add]
  ring

theorem degree_gate_signed_root_jet_third (k s a : ℝ) (Z : DegreeGateParameterJet) :
    (degreeGateSignedRootJet k s Z).ddd a =
      Real.exp (-s+Z.v a)*((1-a*k)*(Z.ddd a+3*Z.d a*Z.dd a+(Z.d a)^3)-3*k*(Z.dd a+(Z.d a)^2)) := by
  simp only [degreeGateSignedRootJet,DegreeGateParameterJet.const,DegreeGateParameterJet.mul,
    zero_mul,mul_zero,zero_add,add_zero,degree_gate_parameter_affineExp_third,Real.exp_add]
  ring

theorem degree_gate_signed_root_jet_mixed_third {T : Type*} (A : Finset T)
    (Z : T→DegreeGateParameterJet) (k : T→ℝ) (s a B m₁ m₂ M₁ M₂ M₃ K : ℝ)
    (ha : 0≤a) (hB : 0≤B) (hm₁ : 0≤m₁) (hm₂ : 0≤m₂)
    (hk : ∀ τ∈A,0≤k τ ∧ a*k τ≤1) (hK : ∑ τ∈A,k τ≤K)
    (hBase : ∀ τ∈A, Real.exp (-s+(Z τ).v a)≤B)
    (hmZ₁ : ∀ τ∈A,|(Z τ).d a|≤m₁) (hmZ₂ : ∀ τ∈A,|(Z τ).dd a|≤m₂)
    (hMZ₁ : ∑ τ∈A,|(Z τ).d a|≤M₁) (hMZ₂ : ∑ τ∈A,|(Z τ).dd a|≤M₂)
    (hMZ₃ : ∑ τ∈A,|(Z τ).ddd a|≤M₃) :
    ∑ τ∈A,|(degreeGateSignedRootJet (k τ) s (Z τ)).ddd a|
      ≤B*(M₃+3*m₁*M₂+m₁^2*M₁+3*(m₂+m₁^2)*K) := by
  simp_rw [degree_gate_signed_root_jet_third]
  exact degree_gate_signed_third_exp_mixed A (fun τ=>Real.exp (-s+(Z τ).v a)) k
    (fun τ=>(Z τ).d a) (fun τ=>(Z τ).dd a) (fun τ=>(Z τ).ddd a)
    a B m₁ m₂ M₁ M₂ M₃ K hB hm₁ hm₂ ha
    (fun τ ht=>by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact hBase τ ht)
    hk hmZ₁ hmZ₂ hMZ₁ hMZ₂ hMZ₃ hK

theorem degree_gate_signed_root_jet_zero_sum {T : Type*} (A : Finset T)
    (Z : T→DegreeGateParameterJet) (k : T→ℝ) (s ℓ E₁ E₂ E₃ U : ℝ)
    (hBase : ∀ τ∈A,(Z τ).v 0=ℓ)
    (hU : (∑ τ∈A,(Z τ).dd 0)=U)
    (hZ : |U+2*s^2|≤E₁)
    (hSq : |(∑ τ∈A,((Z τ).d 0)^2)-2*s^2|≤E₂)
    (hRestrict : |∑ τ∈A,k τ*(Z τ).d 0|≤E₃) :
    |∑ τ∈A,(degreeGateSignedRootJet (k τ) s (Z τ)).dd 0|≤
      Real.exp (-s+ℓ)*(E₁+E₂+2*E₃) := by
  have heq : (∑ τ∈A,(degreeGateSignedRootJet (k τ) s (Z τ)).dd 0)=
      Real.exp (-s+ℓ)*(U+(∑ τ∈A,((Z τ).d 0)^2)-2*(∑ τ∈A,k τ*(Z τ).d 0)) := by
    calc
      _ = ∑ τ∈A,Real.exp (-s+ℓ)*((Z τ).dd 0+((Z τ).d 0)^2-2*(k τ*(Z τ).d 0)) := by
        apply sum_congr rfl
        intro τ hτ
        rw [degree_gate_signed_root_jet_second,hBase τ hτ]
        ring
      _ = _ := by rw [←mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,←mul_sum,hU]
  rw [heq]
  exact degree_gate_signed_root_cancel A s (Real.exp (-s+ℓ)) E₁ E₂ E₃ U (fun τ=>(Z τ).d 0) k
    (Real.exp_nonneg _) hZ hSq hRestrict

end
end JSP960.BookPrivateCavity
