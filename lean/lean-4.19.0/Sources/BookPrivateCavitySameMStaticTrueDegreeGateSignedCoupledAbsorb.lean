module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedDuhamel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set
noncomputable section

theorem degree_gate_signed_coupled_absorb (Z Y P S α β γ δ f g : ℝ)
    (hZ : 0≤Z) (hY : 0≤Y) (hP : 0≤P) (hS : 0≤S) (hβ : 0≤β) (hγ : 0≤γ)
    (h₁ : Y≤S*(γ*Z+δ*Y+g))
    (h₂ : Z≤P*S*(α*Z+β*Y+f))
    (hsmall₁ : S*δ≤1/2) (hsmall₂ : P*S*(α+2*β*S*γ)≤1/2) :
    Z≤2*P*S*(f+2*β*S*g) ∧
      Y≤2*S*(γ*(2*P*S*(f+2*β*S*g))+g) := by
  have hY₁ : Y≤2*S*(γ*Z+g) := by
    have h := mul_le_mul_of_nonneg_right hsmall₁ hY
    linarith only [h,h₁,show S*(γ*Z+δ*Y+g)=S*(γ*Z+g)+S*δ*Y by ring]
  have hZ₁ : Z≤P*S*(α*Z+β*(2*S*(γ*Z+g))+f) :=
    h₂.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hY₁ hβ) _) _) (mul_nonneg hP hS))
  have hZ₂ : Z≤2*P*S*(f+2*β*S*g) := by
    have h := mul_le_mul_of_nonneg_right hsmall₂ hZ
    linarith only [h,hZ₁,show P*S*(α*Z+β*(2*S*(γ*Z+g))+f)=
      (P*S*(α+2*β*S*γ))*Z+P*S*(f+2*β*S*g) by ring]
  exact ⟨hZ₂,hY₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hZ₂ hγ) _) (by positivity))⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
