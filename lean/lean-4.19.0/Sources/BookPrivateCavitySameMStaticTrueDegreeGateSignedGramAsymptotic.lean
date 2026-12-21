module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelGram
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedScalarComposed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set NormedSpace
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem degree_gate_signed_kernel_gram_covariance_error (A E K : V→L[ℝ] V) (h s : ℝ)
    (x y : V) (hh : 0≤h) (hs : 0≤s) :
    let G := h • (ContinuousLinearMap.id ℝ V)+E+h • A
    |⟪K x,G (K y)⟫-s^2*h*⟪A x,A y⟫| ≤
      ‖G‖*(‖K x-s • A x‖*‖K y‖+s*‖A x‖*‖K y-s • A y‖)+
      s^2*(‖A x‖*(‖E‖*‖A y‖+h*‖A (A y)‖)) := by
  intro G
  have hTransport : ⟪s • A x,G (s • A y)⟫=s^2*⟪A x,G (A y)⟫ := by
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  have hFirst := degree_gate_signed_bilinear_replacement G (K x) (K y) (s • A x) (s • A y)
  rw [hTransport,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at hFirst
  have hSecond := degree_gate_signed_covariance_decomposition A E h x y hh
  have hLast : |s^2*⟪A x,G (A y)⟫-s^2*h*⟪A x,A y⟫| ≤ s^2*(‖A x‖*(‖E‖*‖A y‖+h*‖A (A y)‖)) := by
    rw [show s^2*⟪A x,G (A y)⟫-s^2*h*⟪A x,A y⟫=
      s^2*(⟪A x,G (A y)⟫-h*⟪A x,A y⟫) from by ring,abs_mul,abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left hSecond (sq_nonneg s)
  rw [show ⟪K x,G (K y)⟫-s^2*h*⟪A x,A y⟫=
    (⟪K x,G (K y)⟫-s^2*⟪A x,G (A y)⟫)+(s^2*⟪A x,G (A y)⟫-s^2*h*⟪A x,A y⟫) by ring]
  exact (abs_add_le _ _).trans (add_le_add hFirst hLast)

omit [CompleteSpace V] in
theorem degree_gate_signed_kernel_gram_restricted_error (A K G : V→L[ℝ] V) (h s b E₁ E₂ : ℝ)
    (x y : V) (hh : 0<h)
    (hGy : G y=h • y+h • A y+b • y)
    (h₁ : |⟪x,K y⟫-(s*⟪x,A y⟫-s^2/2*⟪A x,A y⟫+(2/h)*(s^2/2-s)*⟪x,y⟫)|≤E₁)
    (h₂ : |⟪x,K (A y)⟫-s*⟪A x,A y⟫|≤E₂) :
    |⟪x,K (G y)⟫-(s*h*⟪x,A y⟫+(s-s^2/2)*h*⟪A x,A y⟫+(s^2-2*s)*⟪x,y⟫)|≤
      h*E₁+h*E₂+|b| *|⟪x,K y⟫| := by
  let z₁ := ⟪x,K y⟫-(s*⟪x,A y⟫-s^2/2*⟪A x,A y⟫+(2/h)*(s^2/2-s)*⟪x,y⟫)
  let z₂ := ⟪x,K (A y)⟫-s*⟪A x,A y⟫
  have hEq : ⟪x,K (G y)⟫-(s*h*⟪x,A y⟫+(s-s^2/2)*h*⟪A x,A y⟫+(s^2-2*s)*⟪x,y⟫)=
      h*z₁+h*z₂+b*⟪x,K y⟫ := by
    rw [hGy]
    simp only [map_add,map_smul,inner_add_right,real_inner_smul_right,z₁,z₂]
    field_simp
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left h₁ hh.le
  · rw [abs_mul,abs_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left h₂ hh.le
  · exact le_of_eq (abs_mul _ _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
