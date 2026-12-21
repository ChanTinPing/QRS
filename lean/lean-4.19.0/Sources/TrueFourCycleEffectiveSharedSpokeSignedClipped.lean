module

public import TrueFourCycleEffectiveSharedSpokeSignedLength
public import TrueFourCycleEffectivePhysicalDyson
public import TrueFourCycleEffectivePhysicalClockClip
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000


theorem effective_shared_spoke_fixed_length_signed_clipped
    (p q : ℕ) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (hM : ∀ i,ContinuousOn (offLifetimeTail (m i)) (Icc (0:ℝ) 1))
    (hR : ∀ i j,ContinuousOn (offLifetimeTail (r i j)) (Icc (0:ℝ) 1))
    (u v : I) (t s : ℝ) (ht : t≤1) (hs : s≤1) :
    let L := EffectiveSpokePathLength p q
    let F := fun z=>effectiveMatrixCLM (I:=I) (effectiveLifetimeTransition m r (effectivePhysicalClockClip z))
    (∑ y : Fin q→I, ∑ x : Fin p→I, ∑ w : I,
      (-1:ℝ)^L * ∫ z,
        effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
          (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v w x y) m r) t s z
          ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
      (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      ∫ z : ℝ×ℝ,if z.1<t ∧ z.2<s then
        (effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p t) *
          effectiveSpokeCentralMatrix m r (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2) *
          (effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) q s))ᵀ) u v
        else 0 ∂effectiveClock.prod effectiveClock := by
  dsimp only
  let L := EffectiveSpokePathLength p q
  let W := fun z=>effectiveLifetimeTransition m r (effectivePhysicalClockClip z)
  let F : ℝ→EffectiveEucEnd I := fun z=>effectiveMatrixCLM (I:=I) (W z)
  let K := offLifetimeTail (m u) t*offLifetimeTail (m v) s
  let X := Fin p→I
  let Y := Fin q→I
  let term (x : X) (y : Y) (w : I) (z : ℝ×ℝ) :=
    effectiveArmOrderedConvolution (effectiveWalkStep W u x) z.1 t *
      (effectiveLifetimeCentral r (effectivePhysicalClockClip z.1) (effectiveWalkTarget u x) w *
        effectivePathSpokeCov (m w) (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2) *
        effectiveLifetimeCentral r (effectivePhysicalClockClip z.2) (effectiveWalkTarget v y) w) *
      effectiveArmOrderedConvolution (effectiveWalkStep W v y) z.2 s
  let E (x : X) (y : Y) (w : I) (z : ℝ×ℝ) :=
    if z.1<t ∧ z.2<s then (-1:ℝ)^L*K*term x y w z else 0
  have hW : Continuous W := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (effective_physical_comp_clamp_continuous _ (hM j)).mul
      (effective_physical_comp_clamp_continuous _ (hR i j))
  have hF : Continuous F := (effective_matrix_clm_continuous (I:=I)).comp hW
  have hChart (z : ℝ) : effectiveOperatorMatrix (F z)=W z := effective_operator_matrix_clm _
  have hI (x : X) (y : Y) (w : I) : Integrable (E x y w) (effectiveClock.prod effectiveClock) := by
    have hx : Continuous (fun z : ℝ×ℝ=>effectiveArmOrderedConvolution (effectiveWalkStep W u x) z.1 t) :=
      (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW u x)).comp
        (continuous_fst.prodMk continuous_const)
    have hy : Continuous (fun z : ℝ×ℝ=>effectiveArmOrderedConvolution (effectiveWalkStep W v y) z.2 s) :=
      (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW v y)).comp
        (continuous_snd.prodMk continuous_const)
    have hc₁ : Continuous (fun z : ℝ×ℝ=>effectivePhysicalClockClip z.1) :=
      effective_physical_clock_clip_continuous.comp continuous_fst
    have hc₂ : Continuous (fun z : ℝ×ℝ=>effectivePhysicalClockClip z.2) :=
      effective_physical_clock_clip_continuous.comp continuous_snd
    have hMax : Continuous (fun z : ℝ×ℝ=>offLifetimeTail (m w)
        (max (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2))) :=
      continuous_iff_continuousOn_univ.mpr ((hM w).comp (hc₁.max hc₂).continuousOn
        (fun z _=>⟨(effective_physical_clock_clip_mem z.1).1.trans (le_max_left _ _),
          max_le (effective_physical_clock_clip_mem z.1).2 (effective_physical_clock_clip_mem z.2).2⟩))
    have hMin : Continuous (fun z : ℝ×ℝ=>offLifetimeTail (m w)
        (min (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2))) :=
      continuous_iff_continuousOn_univ.mpr ((hM w).comp (hc₁.min hc₂).continuousOn
        (fun z _=>⟨le_min (effective_physical_clock_clip_mem z.1).1 (effective_physical_clock_clip_mem z.2).1,
          (min_le_left _ _).trans (effective_physical_clock_clip_mem z.1).2⟩))
    have hCov : Continuous (fun z : ℝ×ℝ=>effectivePathSpokeCov (m w) (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2)) :=
      hMax.mul (continuous_const.sub hMin)
    have hΦ : Continuous (fun z=>((-1:ℝ)^L*K)*term x y w z) :=
      continuous_const.mul ((hx.mul (((effective_physical_comp_clamp_continuous _ (hR _ _)).comp continuous_fst).mul hCov |>.mul
        ((effective_physical_comp_clamp_continuous _ (hR _ _)).comp continuous_snd))).mul hy)
    have hi : Integrable (fun z=>((-1:ℝ)^L*K)*term x y w z) (effectiveClock.prod effectiveClock) := by
      change Integrable _ ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1)))
      rw [Measure.prod_restrict]
      exact (hΦ.continuousOn.integrableOn_compact (μ:=volume.prod volume)
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hCond : MeasurableSet {z : ℝ×ℝ | z.1<t ∧ z.2<s} :=
      (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const)
    have hE : E x y w = {z : ℝ×ℝ | z.1<t ∧ z.2<s}.indicator (fun z=>((-1:ℝ)^L*K)*term x y w z) := by
      funext z
      by_cases hz : z.1<t ∧ z.2<s
      · exact (if_pos hz).trans (indicator_of_mem (show z∈{z : ℝ×ℝ | z.1<t ∧ z.2<s} from hz)
          (fun z=>((-1:ℝ)^L*K)*term x y w z)).symm
      · exact (if_neg hz).trans (indicator_of_not_mem (show z∉{z : ℝ×ℝ | z.1<t ∧ z.2<s} from hz)
          (fun z=>((-1:ℝ)^L*K)*term x y w z)).symm
    rw [hE]
    exact hi.indicator hCond
  have hOne (x : X) (y : Y) (w : I) :
      (-1:ℝ)^L * (∫ z,effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
          (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v w x y) m r) t s z
          ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
      ∫ z,E x y w z ∂effectiveClock.prod effectiveClock := by
    rw [effective_shared_spoke_fixed_path_convolution m r hSym u v w x y t s ht hs,
      integral_prod _ (hI x y w),←integral_const_mul]
    apply integral_congr_ae
    have hMem : ∀ᵐ z ∂effectiveClock, z∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hMem] with a ha
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hMem] with b hb
    by_cases hab : a<t ∧ b<s
    · have hLeft := effective_arm_convolution_with_clamped_weights
        (effectiveWalkStep (effectiveLifetimeTransition m r) u x) ha.1.le hab.1.le ht
      have hRight := effective_arm_convolution_with_clamped_weights
        (effectiveWalkStep (effectiveLifetimeTransition m r) v y) hb.1.le hab.2.le hs
      have hLL : effectiveArmOrderedConvolution (effectiveWalkStep (effectiveLifetimeTransition m r) u x) a t =
          effectiveArmOrderedConvolution (effectiveWalkStep W u x) a t := hLeft
      have hRR : effectiveArmOrderedConvolution (effectiveWalkStep (effectiveLifetimeTransition m r) v y) b s =
          effectiveArmOrderedConvolution (effectiveWalkStep W v y) b s := hRight
      have ha' := effective_physical_clock_clip_eq ⟨ha.1.le,ha.2⟩
      have hb' := effective_physical_clock_clip_eq ⟨hb.1.le,hb.2⟩
      simp only [E,hab,and_self,if_true,hLL,hRR,term,K]
      rw [ha',hb']
      ring
    · simp [E,hab]
  change (∑ y : Y,∑ x : X,∑ w : I,
    (-1:ℝ)^L * (∫ z,effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
      (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v w x y) m r) t s z
      ∂Measure.pi (fun _ : Fin L=>effectiveClock))) = _
  simp_rw [hOne]
  have hSum (x : X) (y : Y) :
      (∑ w : I,∫ z,E x y w z ∂effectiveClock.prod effectiveClock) =
      ∫ z,∑ w : I,E x y w z ∂effectiveClock.prod effectiveClock :=
    (integral_finset_sum univ (fun w _=>hI x y w)).symm
  have hSumX (y : Y) :
      (∑ x : X,∫ z,∑ w : I,E x y w z ∂effectiveClock.prod effectiveClock) =
      ∫ z,∑ x : X,∑ w : I,E x y w z ∂effectiveClock.prod effectiveClock :=
    (integral_finset_sum univ (fun x _=>integrable_finset_sum univ (fun w _=>hI x y w))).symm
  simp_rw [hSum,hSumX]
  rw [←integral_finset_sum univ
    (fun y _=>integrable_finset_sum univ (fun x _=>integrable_finset_sum univ (fun w _=>hI x y w))),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z.1<t ∧ z.2<s
  · simp only [E,hz,and_self,if_true]
    have hFac : (∑ y : Y,∑ x : X,∑ w : I, (-1:ℝ)^L*K*term x y w z) =
        ((-1:ℝ)^L*K)*(∑ y : Y,∑ x : X,∑ w : I,term x y w z) := by
      simp_rw [Finset.mul_sum]
    rw [hFac]
    rw [←show _=∑ y : Y,∑ x : X,∑ w : I,term x y w z from
      effective_spoke_unrestricted_path_matrix W _ _ _ p q z.1 z.2 t s u v]
    change _ = K*((effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p t)) *
      effectiveSpokeCentralMatrix m r (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2) *
      (effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) q s))ᵀ) u v
    rw [effective_unrestricted_walk_is_signed_dyson W hW F hF hChart,
      effective_unrestricted_walk_is_signed_dyson W hW F hF hChart]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.transpose_smul,Matrix.smul_apply,smul_eq_mul]
    have hL : L=p+q+2 := by dsimp [L,EffectiveSpokePathLength]; omega
    rw [hL,pow_add,pow_add]
    unfold effectiveSpokeCentralMatrix
    norm_num;
    ring
  · simp [E,hz]

#print axioms effective_shared_spoke_fixed_length_signed_clipped
end
end JSP960.TrueFourCycle
