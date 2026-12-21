module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set MeasureTheory intervalIntegral NormedSpace
open scoped Classical Interval
noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [NormedSpace ℝ V] [NormedSpace ℝ W] [CompleteSpace V] [CompleteSpace W]

def degreeGateConjugate (L : V≃L[ℝ] W) : (V→L[ℝ] V)→+*(W→L[ℝ] W) where
  toFun A := L.toContinuousLinearMap.comp (A.comp L.symm.toContinuousLinearMap)
  map_one' := by ext x; simp
  map_mul' A B := by ext x; simp [ContinuousLinearMap.mul_apply]
  map_zero' := by ext x; simp
  map_add' A B := by ext x; simp

omit [CompleteSpace V] [CompleteSpace W] in
theorem degree_gate_conjugate_apply (L : V≃L[ℝ] W) (A : V→L[ℝ] V) (v : V) :
    degreeGateConjugate L A (L v)=L (A v) := by
  change L (A (L.symm (L v)))=L (A v)
  rw [L.symm_apply_apply]

omit [CompleteSpace V] [CompleteSpace W] in
theorem degree_gate_conjugate_smul (L : V≃L[ℝ] W) (A : V→L[ℝ] V) (s : ℝ) :
    degreeGateConjugate L (s • A)=s • degreeGateConjugate L A := by
  ext v
  exact L.map_smul _ _

omit [CompleteSpace V] [CompleteSpace W] in
theorem degree_gate_conjugate_continuous (L : V≃L[ℝ] W) :
    Continuous (degreeGateConjugate L) :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

omit [CompleteSpace W] in
theorem degree_gate_conjugate_exp (L : V≃L[ℝ] W) (A : V→L[ℝ] V) (s : ℝ) (v : V) :
    (exp ℝ (s • degreeGateConjugate L A)) (L v)=L ((exp ℝ (s • A)) v) := by
  rw [←degree_gate_conjugate_smul,←map_exp ℝ _ (degree_gate_conjugate_continuous L),
    degree_gate_conjugate_apply]

theorem degree_gate_signed_kernel_conjugate (L : V≃L[ℝ] W) (A : V→L[ℝ] V) (h s : ℝ) (v : V) :
    degreeGateSignedFirstKernel (degreeGateConjugate L A) h s (L v)=L (degreeGateSignedFirstKernel A h s v) := by
  let F (u : ℝ) := (exp ℝ ((-(s-u)) • A)) (A v+((2/h)*(u-1)) • v)
  have hF : Continuous F := (exp_continuous.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)).clm_apply
    (continuous_const.add (((continuous_const.mul (continuous_id.sub continuous_const))).smul continuous_const))
  change (∫ u in (0:ℝ)..s, (exp ℝ ((-(s-u)) • degreeGateConjugate L A))
      (degreeGateConjugate L A (L v)+((2/h)*(u-1)) • L v)) = L (∫ u in (0:ℝ)..s,F u)
  have hI : IntervalIntegrable F volume 0 s := hF.intervalIntegrable 0 s
  have hInt := L.toContinuousLinearMap.intervalIntegral_comp_comm hI
  rw [←show (∫ u in (0:ℝ)..s,L (F u))=L (∫ u in (0:ℝ)..s,F u) by exact hInt]
  apply intervalIntegral.integral_congr
  intro u _
  change (exp ℝ ((-(s-u)) • degreeGateConjugate L A))
      (degreeGateConjugate L A (L v)+((2/h)*(u-1)) • L v) = L (F u)
  rw [degree_gate_conjugate_apply]
  have heq : L (A v)+((2/h)*(u-1)) • L v=L (A v+((2/h)*(u-1)) • v) := by
    rw [L.map_add,L.map_smul]
  rw [heq,degree_gate_conjugate_exp]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
