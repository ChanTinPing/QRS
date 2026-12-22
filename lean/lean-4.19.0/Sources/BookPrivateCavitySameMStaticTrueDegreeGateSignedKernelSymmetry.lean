module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedScalarIntegrated
public import Mathlib.Analysis.InnerProductSpace.Adjoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory NormedSpace ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem degree_gate_signed_selfadjoint_exp (A : V→L[ℝ] V) (s : ℝ)
    (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (exp ((-s) • A)) := by
  apply IsSelfAdjoint.exp
  change star ((-s) • A)=(-s) • A
  rw [star_smul, hA.star_eq]
  simp

theorem degree_gate_signed_kernel_symmetric (A : V→L[ℝ] V) (h s : ℝ)
    (hA : IsSelfAdjoint A) (x v : V) :
    ⟪x,degreeGateSignedFirstKernel A h s v⟫=⟪degreeGateSignedFirstKernel A h s x,v⟫ := by
  let E : ℝ→V→L[ℝ] V := fun u=>exp ((-(s-u)) • A)
  let F (z : V) (u : ℝ) := E u (A z + ((2/h)*(u-1)) • z)
  have hC : Continuous E := by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact hCont.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)
  have hF (z : V) : Continuous (F z) := hC.clm_apply
    (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const))
  have hAs : (A : V→ₗ[ℝ] V).IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  have hEs (u : ℝ) : ((E u : V→L[ℝ] V) : V→ₗ[ℝ] V).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (degree_gate_signed_selfadjoint_exp A _ hA)
  have hB (u : ℝ) : ⟪x,F v u⟫=⟪F x u,v⟫ := by
    have hc : Commute A (E u) := ((Commute.refl A).smul_right (-(s-u))).exp_right
    have hp : E u (A x)=A (E u x) := DFunLike.congr_fun hc.eq.symm x
    have h1 : ⟪x,E u (A v)⟫=⟪E u (A x),v⟫ := by
      rw [hp]
      exact ((hEs u x (A v)).symm.trans (hAs (E u x) v).symm)
    have h2 : ⟪x,E u v⟫=⟪E u x,v⟫ := (hEs u x v).symm
    unfold F
    rw [map_add,map_smul,map_add,map_smul,inner_add_right,inner_add_left,real_inner_smul_right,
      real_inner_smul_left,h1,h2]
  let Lₓ : V→L[ℝ] ℝ := innerSL ℝ x
  let Lᵥ : V→L[ℝ] ℝ := innerSL ℝ v
  change Lₓ (∫ u in (0:ℝ)..s,F v u)=⟪(∫ u in (0:ℝ)..s,F x u),v⟫
  rw [real_inner_comm v]
  change Lₓ (∫ u in (0:ℝ)..s,F v u)=Lᵥ (∫ u in (0:ℝ)..s,F x u)
  rw [←Lₓ.intervalIntegral_comp_comm ((hF v).intervalIntegrable _ _),
    ←Lᵥ.intervalIntegral_comp_comm ((hF x).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  change ⟪x,F v u⟫=⟪v,F x u⟫
  rw [←real_inner_comm v]
  exact hB u

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
