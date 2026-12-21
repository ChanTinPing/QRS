module

public import TrueFourCycleEffectiveDuhamelActualIteration
public import TrueFourCycleEffectivePhysicalWeightedLink
public import TrueFourCycleEffectiveDuhamelMatrixIntegral
public import TrueFourCycleEffectiveFlatMatrix
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set intervalIntegral
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev EffectiveEucEnd (I : Type*) [Fintype I] :=
  EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I

def effectiveOpEntryCLM (i j : I) : EffectiveEucEnd I →L[ℝ] ℝ :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ I) (EuclideanSpace.single j 1))

def effectiveOperatorMatrix (T : EffectiveEucEnd I) : Matrix I I ℝ :=
  fun i j=>effectiveOpEntryCLM i j T

theorem effective_operator_matrix_mul (T U : EffectiveEucEnd I) :
    effectiveOperatorMatrix (T*U) = effectiveOperatorMatrix T*effectiveOperatorMatrix U := by
  ext i j
  change T (U (EuclideanSpace.single j 1)) i = _
  rw [JSP960.BookPrivateCavity.eucOperator_expand]
  rfl

theorem effective_operator_matrix_entry_integral (A : ℝ→EffectiveEucEnd I)
    (hA : Continuous A) {a b : ℝ} (hab : a≤b) :
    effectiveOperatorMatrix (∫ t in a..b,A t) =
      effectiveEntryIntegral (volume.restrict (Ioc a b)) (fun t=>effectiveOperatorMatrix (A t)) := by
  ext i j
  change effectiveOpEntryCLM i j (∫ t in a..b,A t) = _
  rw [←(effectiveOpEntryCLM i j).intervalIntegral_comp_comm (hA.intervalIntegrable a b),
    intervalIntegral.integral_of_le hab]
  rfl

theorem effective_operator_matrix_clm (M : Matrix I I ℝ) :
    effectiveOperatorMatrix (effectiveMatrixCLM M)=M := by
  ext i j
  exact effective_euclidean_matrix_entry M i j

theorem effective_operator_matrix_flat (t b : ℝ) :
    effectiveOperatorMatrix (effectiveFlatBackward
      (effectiveMatrixCLM (flatLinkMatrix : Matrix I I ℝ)) b t) = effectiveFlatMatrix t b := by
  have hh : effectiveFlatBackward (effectiveMatrixCLM (I:=I) flatLinkMatrix) b t =
      effectiveMatrixCLM (I:=I) (effectiveFlatMatrix t b) := by
    simp only [effectiveFlatBackward,effectiveFlatMatrix,map_add,map_one,map_smul]
  rw [hh,effective_operator_matrix_clm]

#print axioms effective_operator_matrix_entry_integral
#print axioms effective_operator_matrix_flat
end
end JSP960.TrueFourCycle
