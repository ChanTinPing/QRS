module

public import TrueFourCycleEffectiveSharedFactorWholeWalk
public import TrueFourCycleEffectivePhysicalClockClip
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Matrix Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 70000

/-- Extension to all vertex labels is exact before repeated labels
are subtracted. The central mark integrates the matrix product of
the two signed ordered arm words at that same time. -/
theorem effective_shared_factor_fixed_total_signed_clipped {L : ℕ} (j : Fin L)
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i k,IsProbabilityMeasure (r i k)]
    (hSym : ∀ i k,r i k=r k i)
    (hM : ∀ i,ContinuousOn (offLifetimeTail (m i)) (Icc (0:ℝ) 1))
    (hR : ∀ i k,ContinuousOn (offLifetimeTail (r i k)) (Icc (0:ℝ) 1))
    (t s : ℝ) (ht : t≤1) (hs : s≤1) (u v : I) :
    let W := fun z=>effectiveLifetimeTransition m r (effectivePhysicalClockClip z)
    let F := fun z=>effectiveMatrixCLM (I:=I) (W z)
    (∑ p : {P : Fin (L+1)→I // P 0=u ∧ P (Fin.last L)=v},
      (-1:ℝ)^(L+1)*effectiveFixedSharedJoint j p.1 m r t s) =
    (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      ∫ z,if z<t ∧ z<s then
        (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) j.val t) *
         effectiveLifetimeCentral r (effectivePhysicalClockClip z) *
         (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) j.rev.val s))ᵀ) u v
        else 0 ∂effectiveClock := by
  dsimp only
  let W := fun z=>effectiveLifetimeTransition m r (effectivePhysicalClockClip z)
  let F : ℝ→EffectiveEucEnd I := fun z=>effectiveMatrixCLM (I:=I) (W z)
  let B := offLifetimeTail (m u) t*offLifetimeTail (m v) s
  let e := effectiveFixedFactorVerticesEquiv j u v
  let probe := fun p : {P : Fin (L+1)→I // P 0=u ∧ P (Fin.last L)=v} =>
    (-1:ℝ)^(L+1)*effectiveFixedSharedJoint j p.1 m r t s
  let X := Fin j.val→I
  let Y := Fin j.rev.val→I
  let term (x : X) (y : Y) z :=
    effectiveArmOrderedConvolution (effectiveWalkStep W u x) z t *
      effectiveLifetimeCentral r (effectivePhysicalClockClip z) (effectiveWalkTarget u x) (effectiveWalkTarget v y) *
      effectiveArmOrderedConvolution (effectiveWalkStep W v y) z s
  let E (x : X) (y : Y) (z : ℝ) :=
    if z<t ∧ z<s then (-1:ℝ)^(L+1)*B*term x y z else 0
  have hW : Continuous W := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    exact (effective_physical_comp_clamp_continuous _ (hM k)).mul
      (effective_physical_comp_clamp_continuous _ (hR i k))
  have hF : Continuous F := (effective_matrix_clm_continuous (I:=I)).comp hW
  have hChart (z : ℝ) : effectiveOperatorMatrix (F z)=W z := effective_operator_matrix_clm _
  have hI (x : X) (y : Y) : Integrable (E x y) effectiveClock := by
    have hx : Continuous (fun z=>effectiveArmOrderedConvolution (effectiveWalkStep W u x) z t) :=
      (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW u x)).comp
        (continuous_id.prodMk continuous_const)
    have hy : Continuous (fun z=>effectiveArmOrderedConvolution (effectiveWalkStep W v y) z s) :=
      (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW v y)).comp
        (continuous_id.prodMk continuous_const)
    have hΦ : Continuous (fun z=>((-1:ℝ)^(L+1)*B)*term x y z) :=
      continuous_const.mul ((hx.mul (effective_physical_comp_clamp_continuous _ (hR _ _))).mul hy)
    have hIn : Integrable (fun z=>((-1:ℝ)^(L+1)*B)*term x y z) effectiveClock :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1)).mp
        (hΦ.intervalIntegrable 0 1)
    have hCond : MeasurableSet {z : ℝ | z<t ∧ z<s} :=
      (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_lt measurable_id measurable_const)
    have hEq : E x y = {z : ℝ | z<t ∧ z<s}.indicator (fun z=>((-1:ℝ)^(L+1)*B)*term x y z) := by
      funext z
      by_cases hz : z<t ∧ z<s
      · exact (ite_eq_left hz).trans (indicator_of_mem (show z∈{z : ℝ | z<t ∧ z<s} from hz) (fun z : ℝ=>((-1:ℝ)^(L+1)*B)*term x y z)).symm
      · exact (ite_eq_right hz).trans (indicator_of_notMem (show z∉{z : ℝ | z<t ∧ z<s} from hz) (fun z : ℝ=>((-1:ℝ)^(L+1)*B)*term x y z)).symm
    rw [hEq]
    exact hIn.indicator hCond
  have hOne (x : X) (y : Y) : probe (e (x,y)) = ∫ z,E x y z ∂effectiveClock := by
    unfold probe effectiveFixedSharedJoint
    change (-1:ℝ)^(L+1)*
      (((Measure.pi fun _ : Fin L=>effectiveClock).prod
        (Measure.pi (effectiveLabelPathLifetimes (effectiveFactorAssemble j u v x y) m r)))
       (EffectiveJointProbeEvent (j.val+1) (j.rev.val+1) t s)).toReal = _
    rw [effective_factor_path_joint_convolution j m r hSym u v x y t s ht hs,
      ←MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    have hSupp : ∀ᵐ z ∂effectiveClock, z ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hSupp] with z hSuppz
    by_cases hz : z<t ∧ z<s
    · have hLeft := effective_arm_convolution_with_clamped_weights
        (effectiveWalkStep (effectiveLifetimeTransition m r) u x) hSuppz.1.le hz.1.le ht
      have hRight := effective_arm_convolution_with_clamped_weights
        (effectiveWalkStep (effectiveLifetimeTransition m r) v y) hSuppz.1.le hz.2.le hs
      simp only [E,hz,true_and,ite_true,hLeft,hRight]
      have hCenter : effectiveLifetimeCentral r z = effectiveLifetimeCentral r (effectivePhysicalClockClip z) :=
        congrArg (effectiveLifetimeCentral r) (effective_physical_clock_clip_eq ⟨hSuppz.1.le,hSuppz.2⟩).symm
      rw [hCenter]
      rw [←mul_assoc]; rfl
    · simp [E,hz]
  have hSigns : (-1:ℝ)^(L+1)=(-1:ℝ)^j.val*(-1:ℝ)^j.rev.val := by
    have hlen : L+1=j.val+j.rev.val+2 := by rw [Fin.val_rev]; omega
    rw [hlen,pow_add,pow_add]
    norm_num
  change (∑ p,probe p)=_
  rw [←e.sum_comp probe,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [hOne]
  have hSum (y : Y) : (∑ x : X, ∫ z,E x y z ∂effectiveClock) =
      ∫ z, (∑ x : X,E x y z) ∂effectiveClock :=
    (MeasureTheory.integral_finsetSum Finset.univ (fun x _=>hI x y)).symm
  have hLift : (∑ y : Y, ∑ x : X, ∫ z,E x y z ∂effectiveClock) =
      ∫ z, (∑ y : Y,∑ x : X,E x y z) ∂effectiveClock := by
    calc
      _ = ∑ y : Y, ∫ z, (∑ x : X,E x y z) ∂effectiveClock :=
        sum_congr rfl (fun y _=>hSum y)
      _ = _ := (MeasureTheory.integral_finsetSum Finset.univ
        (fun y _=>integrable_finsetSum Finset.univ (fun x _=>hI x y))).symm
  change (∑ y : Y, ∑ x : X, ∫ z,E x y z ∂effectiveClock)=_
  rw [hLift]
  rw [←MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z<t ∧ z<s
  · simp only [E,hz,true_and,ite_true]
    have hFac : (∑ y : Y,∑ x : X, (-1:ℝ)^(L+1)*B*term x y z) =
        ((-1:ℝ)^(L+1)*B)*(∑ y : Y,∑ x : X,term x y z) := by
      simp_rw [Finset.mul_sum]
    rw [hFac]
    rw [←show _ = ∑ y : Y, ∑ x : X,term x y z from
      effective_unrestricted_meeting_matrix W W (effectiveLifetimeCentral r (effectivePhysicalClockClip z)) j.val j.rev.val z t s u v]
    change _ = B * ((effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) j.val t))
      * effectiveLifetimeCentral r (effectivePhysicalClockClip z) *
      (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) j.rev.val s))ᵀ) u v
    rw [effective_unrestricted_walk_is_signed_dyson W hW F hF hChart,
      effective_unrestricted_walk_is_signed_dyson W hW F hF hChart]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.transpose_smul,Matrix.smul_apply,smul_eq_mul]
    rw [hSigns]
    ring
  · simp [E,hz]

#print axioms effective_shared_factor_fixed_total_signed_clipped
end
end JSP960.TrueFourCycle
