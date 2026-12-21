module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedScalarKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set NormedSpace
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem degree_gate_signed_scalar_parent_integrand (A : V→L[ℝ] V)
    (B t c : ℝ) (x v : V) (ht : 0≤t) (hB : 0≤B)
    (hSym : ∀ u w : V, ⟪u,A w⟫=⟪A u,w⟫)
    (hOp : ∀ u∈Icc 0 t, ‖exp ℝ ((-u) • A)‖≤B) :
    |⟪x,(exp ℝ ((-t) • A)) (A v+c • v)⟫ -
      (⟪x,A v⟫-t*⟪A x,A v⟫+c*⟪x,v⟫)| ≤
      ‖A x‖*(B*t^2*‖A (A v)‖)+|c| *(B*t*‖A x‖*‖v‖) := by
  let E := exp ℝ ((-t) • A)
  have h2 := degree_gate_signed_exp_shifted_second A t B x v ht hB hSym hOp
  have h1 := degree_gate_signed_exp_shifted_first A t B x v ht hB hSym hOp
  change |⟪x,E (A v+c • v)⟫-(⟪x,A v⟫-t*⟪A x,A v⟫+c*⟪x,v⟫)|≤_
  change |⟪x,E (A v)-A v+t • A (A v)⟫|≤_ at h2
  change |⟪x,E v-v⟫|≤_ at h1
  rw [map_add,map_smul,inner_add_right,real_inner_smul_right]
  have heq : ⟪x,E (A v)⟫+c*⟪x,E v⟫-(⟪x,A v⟫-t*⟪A x,A v⟫+c*⟪x,v⟫) =
      ⟪x,E (A v)-A v+t • A (A v)⟫+c*⟪x,E v-v⟫ := by
    rw [inner_add_right,inner_sub_right,real_inner_smul_right,inner_sub_right,hSym x (A v)]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add h2 ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
