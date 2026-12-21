module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedScalarIntegrated
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem degree_gate_signed_bilinear_replacement (G : V→L[ℝ] V) (u v u₀ v₀ : V) :
    |⟪u,G v⟫-⟪u₀,G v₀⟫|≤
      ‖G‖*(‖u-u₀‖*‖v‖+‖u₀‖*‖v-v₀‖) := by
  have hEq : ⟪u,G v⟫-⟪u₀,G v₀⟫=⟪u-u₀,G v⟫+⟪u₀,G (v-v₀)⟫ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (G.le_opNorm v) (norm_nonneg _))) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (G.le_opNorm (v-v₀)) (norm_nonneg _)))).trans_eq (by ring)

theorem degree_gate_signed_covariance_decomposition (C E : V→L[ℝ] V) (h : ℝ) (x y : V)
    (hh : 0≤h) :
    |⟪C x, (h • (ContinuousLinearMap.id ℝ V)+E+h • C) (C y)⟫-h*⟪C x,C y⟫|≤
      ‖C x‖*(‖E‖*‖C y‖+h*‖C (C y)‖) := by
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply]
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rw [show h*⟪C x,C y⟫+⟪C x,E (C y)⟫+h*⟪C x,C (C y)⟫-h*⟪C x,C y⟫=
    ⟪C x,E (C y)⟫+h*⟪C x,C (C y)⟫ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hh]
  exact (add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (E.le_opNorm (C y)) (norm_nonneg _))) (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hh)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
