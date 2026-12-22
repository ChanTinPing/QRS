module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelSymmetry
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedCovariance
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set NormedSpace intervalIntegral Finset
open scoped RealInnerProductSpace Interval BigOperators Classical
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def degreeGateSignedKernelOperator (A : V→L[ℝ] V) (h s : ℝ) : V→L[ℝ] V :=
  ∫ u in (0:ℝ)..s,(exp ((-(s-u)) • A))*(A+((2/h)*(u-1)) • (1:V→L[ℝ] V))

theorem degree_gate_signed_kernel_operator_apply (A : V→L[ℝ] V) (h s : ℝ) (v : V) :
    degreeGateSignedKernelOperator A h s v=degreeGateSignedFirstKernel A h s v := by
  let F (u : ℝ) := (exp ((-(s-u)) • A))*(A+((2/h)*(u-1)) • (1:V→L[ℝ] V))
  have hC : Continuous F := by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact (hCont.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)).mul
      (continuous_const.add (((continuous_const.mul (continuous_id.sub continuous_const))).smul continuous_const))
  have hI : IntervalIntegrable F volume 0 s := hC.intervalIntegrable 0 s
  let L := ContinuousLinearMap.apply ℝ V v
  change L (∫ u in (0:ℝ)..s,F u)=_
  rw [←L.intervalIntegral_comp_comm hI]
  apply intervalIntegral.integral_congr
  intro u _
  change F u v=_
  rfl

theorem degree_gate_signed_kernel_operator_symm (A : V→L[ℝ] V) (h s : ℝ)
    (hA : IsSelfAdjoint A) (x v : V) :
    ⟪x,degreeGateSignedKernelOperator A h s v⟫=⟪degreeGateSignedKernelOperator A h s x,v⟫ := by
  simp only [degree_gate_signed_kernel_operator_apply]
  exact degree_gate_signed_kernel_symmetric A h s hA x v

def degreeGateSignedGram {T : Type*} (U : Finset T) (w : T→V) : V→L[ℝ] V :=
  ∑ τ∈U,(innerSL ℝ (w τ)).smulRight (w τ)

omit [CompleteSpace V] in
theorem degree_gate_signed_gram_apply {T : Type*} (U : Finset T) (w : T→V) (x : V) :
    degreeGateSignedGram U w x=∑ τ∈U,⟪w τ,x⟫ • w τ := by
  unfold degreeGateSignedGram
  exact map_sum (ContinuousLinearMap.apply ℝ V x) (fun τ => (innerSL ℝ (w τ)).smulRight (w τ)) U



omit [CompleteSpace V] in
theorem degree_gate_signed_gram_pair {T : Type*} (U : Finset T) (w : T→V) (x y : V) :
    ⟪x,degreeGateSignedGram U w y⟫=∑ τ∈U,⟪x,w τ⟫*⟪y,w τ⟫ := by
  rw [degree_gate_signed_gram_apply,inner_sum]
  apply sum_congr rfl
  intro τ _
  rw [real_inner_smul_right,real_inner_comm (w τ) y,mul_comm]

theorem degree_gate_signed_kernel_gram_covariance {T : Type*} (U : Finset T) (w : T→V)
    (A : V→L[ℝ] V) (h s : ℝ) (hA : IsSelfAdjoint A) (x y : V) :
    let K := degreeGateSignedKernelOperator A h s
    (∑ τ∈U,⟪x,K (w τ)⟫*⟪y,K (w τ)⟫)=⟪K x,degreeGateSignedGram U w (K y)⟫ := by
  intro K
  rw [degree_gate_signed_gram_pair]
  apply sum_congr rfl
  intro τ _
  rw [degree_gate_signed_kernel_operator_symm A h s hA x,
    degree_gate_signed_kernel_operator_symm A h s hA y]

theorem degree_gate_signed_kernel_gram_restricted {T : Type*} (U : Finset T) (w : T→V)
    (A : V→L[ℝ] V) (h s : ℝ) (hA : IsSelfAdjoint A) (x y : V) :
    let K := degreeGateSignedKernelOperator A h s
    (∑ τ∈U,⟪x,K (w τ)⟫*⟪y,w τ⟫)=⟪x,K (degreeGateSignedGram U w y)⟫ := by
  intro K
  rw [degree_gate_signed_kernel_operator_symm A h s hA x,degree_gate_signed_gram_pair]
  apply sum_congr rfl
  intro τ _
  rw [degree_gate_signed_kernel_operator_symm A h s hA x]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
