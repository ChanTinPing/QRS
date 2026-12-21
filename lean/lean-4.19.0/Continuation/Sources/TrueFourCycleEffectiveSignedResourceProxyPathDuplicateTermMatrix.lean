module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateMiddleSum
public import TrueFourCycleEffectiveSignedResourceProxyPathTwoArrivalsMatrix
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveJointWalk
public import TrueFourCycleEffectiveMixedDuplicateIntegrable
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 7500000 in
theorem effective_proxy_duplicate_term_matrix
    (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    (p k q : ℕ) (U V : ℝ) (u v : I) :
    let μ := (effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    (∑ x : Fin p→I,∑ y : Fin q→I,∑ w : Fin k→I,
      ∫ z, effectiveArmOrderedConvolution (effectiveWalkStep W u x) (z.1 0) U *
        (∏ i : Fin (k+1),effectiveDuplicateWeightOnWalk W W z.1 (fun j=>z.2 j.rev)
          (effectiveWalkTarget u x) (Fin.snoc w (effectiveWalkTarget v y)) i) *
        effectiveArmOrderedConvolution (effectiveWalkStep W v y) (z.2 0) V ∂μ) =
    effectiveEntryIntegral μ (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false (z.1 0) F (fun _=>1) p U) *
      effectiveDuplicatePathProduct W W (k+1) z.1 (fun j=>z.2 j.rev) *
      (effectiveOperatorMatrix (orderedLinkDyson false (z.2 0) F (fun _=>1) q V))ᵀ) u v := by
  intro μ F
  let X := Fin p→I
  let Y := Fin q→I
  let B := Fin k→I
  let Z := (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)
  let A (x : X) (z : Z) := effectiveArmOrderedConvolution (effectiveWalkStep W u x) (z.1 0) U
  let R (y : Y) (z : Z) := effectiveArmOrderedConvolution (effectiveWalkStep W v y) (z.2 0) V
  let Bc (x : X) (y : Y) (w : B) (z : Z) := ∏ i,
    effectiveDuplicateWeightOnWalk W W z.1 (fun j=>z.2 j.rev)
      (effectiveWalkTarget u x) (Fin.snoc w (effectiveWalkTarget v y)) i
  let K (x : X) (y : Y) (w : B) (z : Z) := A x z*Bc x y w z*R y z
  have hA (x : X) : Continuous (A x) :=
    (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW u x)).comp
      (show Continuous (fun z : Z=>(z.1 0,U)) by unfold Z; fun_prop)
  have hR (y : Y) : Continuous (R y) :=
    (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW v y)).comp
      (show Continuous (fun z : Z=>(z.2 0,V)) by unfold Z; fun_prop)
  have hB (x : X) (y : Y) (w : B) : Continuous (Bc x y w) := by
    unfold Bc effectiveDuplicateWeightOnWalk effectiveWalkStep
    apply continuous_finset_prod _
    intro i _
    exact (((continuous_apply _).comp ((continuous_apply _).comp hW)).comp
      ((continuous_apply i).comp continuous_fst)).mul
      (((continuous_apply _).comp ((continuous_apply _).comp hW)).comp
        ((continuous_apply i.rev).comp continuous_snd))
  have hI (x : X) (y : Y) (w : B) : Integrable (K x y w) μ :=
    effective_duplicate_ordered_integrable_continuous (k+1) U V _ (((hA x).mul (hB x y w)).mul (hR y))
  change (∑ x : X,∑ y : Y,∑ w : B,∫ z,K x y w z ∂μ)=_
  have hSum₁ (x : X) (y : Y) := (integral_finset_sum Finset.univ (fun w _=>hI x y w)).symm
  refine Eq.trans (Finset.sum_congr rfl (fun x _=>Finset.sum_congr rfl (fun y _=>hSum₁ x y))) ?_
  have hI₂ (x : X) (y : Y) : Integrable (fun z=>∑ w : B,K x y w z) μ :=
    integrable_finset_sum _ (fun w _=>hI x y w)
  have hSum₂ (x : X) := (integral_finset_sum Finset.univ (fun y _=>hI₂ x y)).symm
  refine Eq.trans (Finset.sum_congr rfl (fun x _=>hSum₂ x)) ?_
  have hI₃ (x : X) : Integrable (fun z=>∑ y : Y,∑ w : B,K x y w z) μ :=
    integrable_finset_sum _ (fun y _=>hI₂ x y)
  rw [←integral_finset_sum Finset.univ (fun x _=>hI₃ x)]
  unfold effectiveEntryIntegral
  apply integral_congr_ae
  filter_upwards [] with z
  have hK (x : X) (y : Y) : (∑ w : B,K x y w z) =
      A x z * effectiveDuplicatePathProduct W W (k+1) z.1 (fun j=>z.2 j.rev)
        (effectiveWalkTarget u x) (effectiveWalkTarget v y) * R y z := by
    unfold K
    rw [←Finset.sum_mul,←Finset.mul_sum]
    unfold Bc
    rw [effective_proxy_duplicate_middle_fixed_target_sum]
  simp_rw [hK]
  rw [Finset.sum_comm]
  rw [←show _=∑ y : Y,∑ x : X,A x z *
      effectiveDuplicatePathProduct W W (k+1) z.1 (fun j=>z.2 j.rev)
        (effectiveWalkTarget u x) (effectiveWalkTarget v y)*R y z from
    effective_proxy_unrestricted_two_arrivals_matrix W W
      (effectiveDuplicatePathProduct W W (k+1) z.1 (fun j=>z.2 j.rev)) p q (z.1 0) (z.2 0) U V u v]
  let E := fun z=>effectiveMatrixCLM (I:=I) (W z)
  have hE : Continuous E := effective_matrix_clm_continuous.comp hW
  have hChart (s : ℝ) : effectiveOperatorMatrix (E s)=W s := effective_operator_matrix_clm _
  rw [effective_proxy_walk_is_positive_dyson W hW E hE hChart,
      effective_proxy_walk_is_positive_dyson W hW E hE hChart]

#print axioms effective_proxy_duplicate_term_matrix
end
end JSP960.TrueFourCycle
