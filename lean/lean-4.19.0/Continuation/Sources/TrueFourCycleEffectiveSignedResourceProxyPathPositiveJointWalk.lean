module

public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveJointClock
public import TrueFourCycleEffectiveSharedSpokeSignedClipped
public import TrueFourCycleEffectiveMixedPositiveTermOrientation
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set
open scoped BigOperators Interval
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 2800000

/-- The negative Volterra field produces the unsigned expansion,
because the recursion itself contributes one minus per step. -/
theorem effective_proxy_walk_is_positive_dyson
    (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    (hChart : ∀ t,effectiveOperatorMatrix (F t)=W t)
    (k : ℕ) (a b : ℝ) :
    effectiveOperatorMatrix (orderedLinkDyson false a (fun t=>-F t) (fun _=>1) k b) =
      effectiveUnrestrictedArm W k a b := by
  induction k generalizing b with
  | zero =>
    simp only [orderedLinkDyson,effective_unrestricted_arm_zero]
    simpa only [map_one] using effective_operator_matrix_clm (1 : Matrix I I ℝ)
  | succ k ih =>
    ext i j
    rw [effective_ordered_dyson_matrix_recurrence false a (fun t=>-F t) (fun _=>1)
      hF.neg continuous_const,←intervalIntegral.integral_neg]
    simp only [Bool.false_eq_true,ite_false,effective_operator_matrix_negate,
      hChart,ih,neg_mul,Matrix.neg_apply,neg_neg]
    rw [effective_unrestricted_arm_succ W hW k a b i j]

def effectiveProxyJointPhysicalSpokeMatrix (m : I→Measure ℝ)
    (r : I→I→Measure ℝ) (a b : ℝ) : Matrix I I ℝ :=
  effectiveLifetimeCentral r a*
    diagonal (fun i=>offLifetimeTail (m i) (max a b))*(effectiveLifetimeCentral r b)ᵀ

theorem effective_proxy_joint_spoke_fixed_path_convolution {I : Type*} {p q : ℕ}
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (u v w : I) (x : Fin p→I) (y : Fin q→I)
    (t s : ℝ) (ht : t≤1) (hs : s≤1) :
    let L := EffectiveSpokePathLength p q
    let P := effectiveSpokeAssemble u v w x y
    let ν := effectiveLabelPathLifetimes P m r
    let W := effectiveLifetimeTransition m r
    (∫ z,effectiveJointMarkWeight ν (p+1) (q+1) t s z
        ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
      ∫ a,∫ b, if a<t ∧ b<s then
        (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
        (effectiveArmOrderedConvolution (effectiveWalkStep W u x) a t *
          (effectiveLifetimeCentral r a (effectiveWalkTarget u x) w *
            offLifetimeTail (m w) (max a b) *
            effectiveLifetimeCentral r b (effectiveWalkTarget v y) w) *
          effectiveArmOrderedConvolution (effectiveWalkStep W v y) b s)
        else 0 ∂effectiveClock ∂effectiveClock := by
  dsimp only
  let P := effectiveSpokeAssemble u v w x y
  let ν := effectiveLabelPathLifetimes P m r
  let W := effectiveLifetimeTransition m r
  rw [effective_proxy_joint_spoke_conditional_arm_integral (p:=p) (q:=q) rfl (fun _=>effectiveClock) ν t s]
  dsimp only
  have hU : ∀ᵐ z ∂effectiveClock, z∈Ioc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  obtain ⟨h0,h1,hm,hRL,hRR⟩ := effective_spoke_path_terminal_resources m r hSym u v w x y
  have hL := effective_spoke_path_step_left m r u v w x y
  have hR := effective_spoke_path_step_right m r hSym u v w x y
  dsimp only at h0 h1 hm hRL hRR hL hR
  apply integral_congr_ae
  filter_upwards [hU] with a ha
  apply integral_congr_ae
  filter_upwards [hU] with b hb
  obtain ⟨hL',hR'⟩ := effective_spoke_ordinary_arm_mass (L:=EffectiveSpokePathLength p q)
    (p:=p) (q:=q) (by dsimp [EffectiveSpokePathLength]; omega)
    (by dsimp [EffectiveSpokePathLength]; omega) ν t s a b
  rw [hL',hR',hL,hR,effectiveProxyJointSpokePhysicalCenter]
  simp only [ν,P,h0,h1,hm,hRL,hRR]
  by_cases hab : a<t ∧ b<s
  · rw [ite_eq_left hab,ite_eq_left hab]
    rw [effective_uniform_arm_eq_ordered_convolution _ (effective_lifetime_walk_weight_measurable m r u x)
        (effective_lifetime_walk_weight_abs m r u x) ha.1.le hab.1.le ht,
      effective_uniform_arm_eq_ordered_convolution _ (effective_lifetime_walk_weight_measurable m r v y)
        (effective_lifetime_walk_weight_abs m r v y) hb.1.le hab.2.le hs]
    unfold effectiveLifetimeCentral
    ring
  · simp only [ite_eq_right hab,zero_mul]

theorem effective_proxy_joint_spoke_fixed_length_positive
    (p q : ℕ) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (hM : ∀ i,ContinuousOn (offLifetimeTail (m i)) (Icc (0:ℝ) 1))
    (hR : ∀ i j,ContinuousOn (offLifetimeTail (r i j)) (Icc (0:ℝ) 1))
    (u v : I) (t s : ℝ) (ht : t≤1) (hs : s≤1) :
    let L := EffectiveSpokePathLength p q
    let F := fun z=>effectiveMatrixCLM (I:=I) (effectiveLifetimeTransition m r (effectivePhysicalClockClip z))
    (∑ y : Fin q→I, ∑ x : Fin p→I, ∑ w : I,
      ∫ z,
        effectiveJointMarkWeight
          (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v w x y) m r) (p+1) (q+1) t s z
          ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
      (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      ∫ z : ℝ×ℝ,if z.1<t ∧ z.2<s then
        (effectiveOperatorMatrix (orderedLinkDyson false z.1 (fun u=>-F u) (fun _=>1) p t) *
          effectiveProxyJointPhysicalSpokeMatrix m r (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2) *
          (effectiveOperatorMatrix (orderedLinkDyson false z.2 (fun u=>-F u) (fun _=>1) q s))ᵀ) u v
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
        offLifetimeTail (m w) (max (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2)) *
        effectiveLifetimeCentral r (effectivePhysicalClockClip z.2) (effectiveWalkTarget v y) w) *
      effectiveArmOrderedConvolution (effectiveWalkStep W v y) z.2 s
  let E (x : X) (y : Y) (w : I) (z : ℝ×ℝ) :=
    if z.1<t ∧ z.2<s then K*term x y w z else 0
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
      continuousOn_univ.mp ((hM w).comp (hc₁.max hc₂).continuousOn
        (fun z _=>⟨(effective_physical_clock_clip_mem z.1).1.trans (le_max_left _ _),
          max_le (effective_physical_clock_clip_mem z.1).2 (effective_physical_clock_clip_mem z.2).2⟩))
    have hΦ : Continuous (fun z=>K*term x y w z) :=
      continuous_const.mul ((hx.mul (((effective_physical_comp_clamp_continuous _ (hR _ _)).comp continuous_fst).mul hMax |>.mul
        ((effective_physical_comp_clamp_continuous _ (hR _ _)).comp continuous_snd))).mul hy)
    have hi : Integrable (fun z=>K*term x y w z) (effectiveClock.prod effectiveClock) := by
      change Integrable _ ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1)))
      rw [Measure.prod_restrict]
      exact (hΦ.continuousOn.integrableOn_compact (μ:=volume.prod volume)
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hCond : MeasurableSet {z : ℝ×ℝ | z.1<t ∧ z.2<s} :=
      (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const)
    have hE : E x y w = {z : ℝ×ℝ | z.1<t ∧ z.2<s}.indicator (fun z=>K*term x y w z) := by
      funext z
      by_cases hz : z.1<t ∧ z.2<s
      · exact (ite_eq_left hz).trans (indicator_of_mem (show z∈{z : ℝ×ℝ | z.1<t ∧ z.2<s} from hz)
          (fun z=>K*term x y w z)).symm
      · exact (ite_eq_right hz).trans (indicator_of_notMem (show z∉{z : ℝ×ℝ | z.1<t ∧ z.2<s} from hz)
          (fun z=>K*term x y w z)).symm
    rw [hE]
    exact hi.indicator hCond
  have hOne (x : X) (y : Y) (w : I) :
      (∫ z,effectiveJointMarkWeight
          (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v w x y) m r) (p+1) (q+1) t s z
          ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
      ∫ z,E x y w z ∂effectiveClock.prod effectiveClock := by
    rw [effective_proxy_joint_spoke_fixed_path_convolution m r hSym u v w x y t s ht hs,
      integral_prod _ (hI x y w)]
    apply integral_congr_ae
    have hMem : ∀ᵐ z ∂effectiveClock, z∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hMem] with a ha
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
      simp only [E,hab,and_self,ite_true,hLL,hRR,term,K]
      rw [ha',hb']
    · simp [E,hab]
  change (∑ y : Y,∑ x : X,∑ w : I,
    (∫ z,effectiveJointMarkWeight
      (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v w x y) m r) (p+1) (q+1) t s z
      ∂Measure.pi (fun _ : Fin L=>effectiveClock))) = _
  simp_rw [hOne]
  have hSum (x : X) (y : Y) :
      (∑ w : I,∫ z,E x y w z ∂effectiveClock.prod effectiveClock) =
      ∫ z,∑ w : I,E x y w z ∂effectiveClock.prod effectiveClock :=
    (integral_finsetSum univ (fun w _=>hI x y w)).symm
  have hSumX (y : Y) :
      (∑ x : X,∫ z,∑ w : I,E x y w z ∂effectiveClock.prod effectiveClock) =
      ∫ z,∑ x : X,∑ w : I,E x y w z ∂effectiveClock.prod effectiveClock :=
    (integral_finsetSum univ (fun x _=>integrable_finsetSum univ (fun w _=>hI x y w))).symm
  simp_rw [hSum,hSumX]
  rw [←integral_finsetSum univ
    (fun y _=>integrable_finsetSum univ (fun x _=>integrable_finsetSum univ (fun w _=>hI x y w))),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z.1<t ∧ z.2<s
  · simp only [E,hz,and_self,ite_true]
    have hFac : (∑ y : Y,∑ x : X,∑ w : I, K*term x y w z) =
        K*(∑ y : Y,∑ x : X,∑ w : I,term x y w z) := by
      simp_rw [Finset.mul_sum]
    rw [hFac]
    rw [←show _=∑ y : Y,∑ x : X,∑ w : I,term x y w z from
      effective_spoke_unrestricted_path_matrix W _ _ _ p q z.1 z.2 t s u v]
    change _ = K*((effectiveOperatorMatrix (orderedLinkDyson false z.1 (fun u=>-F u) (fun _=>1) p t)) *
      effectiveProxyJointPhysicalSpokeMatrix m r (effectivePhysicalClockClip z.1) (effectivePhysicalClockClip z.2) *
      (effectiveOperatorMatrix (orderedLinkDyson false z.2 (fun u=>-F u) (fun _=>1) q s))ᵀ) u v
    rw [effective_proxy_walk_is_positive_dyson W hW F hF hChart,
      effective_proxy_walk_is_positive_dyson W hW F hF hChart]
    rfl
  · simp [E,hz]

#print axioms effective_proxy_joint_spoke_fixed_length_positive
end
end JSP960.TrueFourCycle
