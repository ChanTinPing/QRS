module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedGramAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem degree_gate_signed_restricted_center_diagonal (A K G : V→L[ℝ] V)
    (h s b E₁ E₂ ζ : ℝ) (x : V) (hh : 0<h)
    (hGy : G x=h • x+h • A x+b • x)
    (hxy : ⟪x,x⟫=1) (hAx : ⟪x,A x⟫=0)
    (hA2 : |h*⟪A x,A x⟫-2|≤ζ)
    (h₁ : |⟪x,K x⟫-(s*⟪x,A x⟫-s^2/2*⟪A x,A x⟫+(2/h)*(s^2/2-s)*⟪x,x⟫)|≤E₁)
    (h₂ : |⟪x,K (A x)⟫-s*⟪A x,A x⟫|≤E₂) :
    |⟪x,K (G x)⟫|≤h*E₁+h*E₂+|b| *|⟪x,K x⟫|+|s-s^2/2| *ζ := by
  have H := degree_gate_signed_kernel_gram_restricted_error A K G h s b E₁ E₂ x x hh hGy h₁ h₂
  rw [hxy,hAx] at H
  have hEq : s*h*0+(s-s^2/2)*h*⟪A x,A x⟫+(s^2-2*s)*1=
      (s-s^2/2)*(h*⟪A x,A x⟫-2) := by ring
  rw [hEq] at H
  have hW : |(s-s^2/2)*(h*⟪A x,A x⟫-2)|≤|s-s^2/2| *ζ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hA2 (abs_nonneg _)
  have hS := (abs_add_le (⟪x,K (G x)⟫-(s-s^2/2)*(h*⟪A x,A x⟫-2))
    ((s-s^2/2)*(h*⟪A x,A x⟫-2))).trans (add_le_add H hW)
  rwa [sub_add_cancel] at hS

theorem degree_gate_signed_restricted_center_neighbor (A K G : V→L[ℝ] V)
    (h s b E₁ E₂ ζ : ℝ) (x y : V) (hh : 0<h)
    (hGy : G y=h • y+h • A y+b • y)
    (hxy : ⟪x,y⟫=0) (hAx : h*⟪x,A y⟫=1)
    (hA2 : |h*⟪A x,A y⟫|≤ζ)
    (h₁ : |⟪x,K y⟫-(s*⟪x,A y⟫-s^2/2*⟪A x,A y⟫+(2/h)*(s^2/2-s)*⟪x,y⟫)|≤E₁)
    (h₂ : |⟪x,K (A y)⟫-s*⟪A x,A y⟫|≤E₂) :
    |⟪x,K (G y)⟫-s|≤h*E₁+h*E₂+|b| *|⟪x,K y⟫|+|s-s^2/2| *ζ := by
  have H := degree_gate_signed_kernel_gram_restricted_error A K G h s b E₁ E₂ x y hh hGy h₁ h₂
  have hEq : s*h*⟪x,A y⟫+(s-s^2/2)*h*⟪A x,A y⟫+(s^2-2*s)*⟪x,y⟫=
      s+(s-s^2/2)*(h*⟪A x,A y⟫) := by
    rw [hxy,show s*h*⟪x,A y⟫=s by rw [mul_assoc,hAx,mul_one]]
    ring
  rw [hEq] at H
  have hW : |(s-s^2/2)*(h*⟪A x,A y⟫)|≤|s-s^2/2| *ζ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hA2 (abs_nonneg _)
  have hS := (abs_add_le (⟪x,K (G y)⟫-(s+(s-s^2/2)*(h*⟪A x,A y⟫)))
    ((s-s^2/2)*(h*⟪A x,A y⟫))).trans (add_le_add H hW)
  simpa only [←sub_sub,sub_add_cancel] using hS

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
