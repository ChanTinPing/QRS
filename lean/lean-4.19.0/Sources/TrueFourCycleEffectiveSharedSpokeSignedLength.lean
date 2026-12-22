module

public import TrueFourCycleEffectiveSharedSpokeWholeWalk
public import TrueFourCycleEffectivePhysicalDyson
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

def effectiveSpokeCentralMatrix (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (a b : ℝ) : Matrix I I ℝ :=
  effectiveLifetimeCentral r a * diagonal (fun i=>effectivePathSpokeCov (m i) a b) *
    (effectiveLifetimeCentral r b)ᵀ

theorem effective_shared_spoke_fixed_length_signed
    (p q : ℕ) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (hM : ∀ i,Continuous (offLifetimeTail (m i)))
    (hR : ∀ i j,Continuous (offLifetimeTail (r i j)))
    (u v : I) (t s : ℝ) (ht : t≤1) (hs : s≤1) :
    let L := EffectiveSpokePathLength p q
    let F := fun z=>effectiveMatrixCLM (I:=I) (effectiveLifetimeTransition m r z)
    (∑ y : Fin q→I, ∑ x : Fin p→I, ∑ w : I,
      (-1:ℝ)^L * ∫ z,
        effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
          (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v w x y) m r) t s z
          ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
      (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      ∫ z : ℝ×ℝ,if z.1<t ∧ z.2<s then
        (effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p t) *
          effectiveSpokeCentralMatrix m r z.1 z.2 *
          (effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) q s))ᵀ) u v
        else 0 ∂effectiveClock.prod effectiveClock := by
  dsimp only
  let L := EffectiveSpokePathLength p q
  let W := effectiveLifetimeTransition m r
  let F : ℝ→EffectiveEucEnd I := fun z=>effectiveMatrixCLM (I:=I) (W z)
  let K := offLifetimeTail (m u) t*offLifetimeTail (m v) s
  let X := Fin p→I
  let Y := Fin q→I
  let term (x : X) (y : Y) (w : I) (z : ℝ×ℝ) :=
    effectiveArmOrderedConvolution (effectiveWalkStep W u x) z.1 t *
      (effectiveLifetimeCentral r z.1 (effectiveWalkTarget u x) w *
        effectivePathSpokeCov (m w) z.1 z.2 *
        effectiveLifetimeCentral r z.2 (effectiveWalkTarget v y) w) *
      effectiveArmOrderedConvolution (effectiveWalkStep W v y) z.2 s
  let E (x : X) (y : Y) (w : I) (z : ℝ×ℝ) :=
    if z.1<t ∧ z.2<s then (-1:ℝ)^L*K*term x y w z else 0
  have hW : Continuous W := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hM j).mul (hR i j)
  have hF : Continuous F := (effective_matrix_clm_continuous (I:=I)).comp hW
  have hChart (z : ℝ) : effectiveOperatorMatrix (F z)=W z := effective_operator_matrix_clm _
  have hI (x : X) (y : Y) (w : I) : Integrable (E x y w) (effectiveClock.prod effectiveClock) := by
    have hx : Continuous (fun z : ℝ×ℝ=>effectiveArmOrderedConvolution (effectiveWalkStep W u x) z.1 t) :=
      (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW u x)).comp
        (continuous_fst.prodMk continuous_const)
    have hy : Continuous (fun z : ℝ×ℝ=>effectiveArmOrderedConvolution (effectiveWalkStep W v y) z.2 s) :=
      (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW v y)).comp
        (continuous_snd.prodMk continuous_const)
    have hCov : Continuous (fun z : ℝ×ℝ=>effectivePathSpokeCov (m w) z.1 z.2) :=
      ((hM w).comp (continuous_fst.max continuous_snd)).mul
        (continuous_const.sub ((hM w).comp (continuous_fst.min continuous_snd)))
    have hΦ : Continuous (fun z=>((-1:ℝ)^L*K)*term x y w z) :=
      continuous_const.mul ((hx.mul (((hR _ _).comp continuous_fst).mul hCov |>.mul
        ((hR _ _).comp continuous_snd))).mul hy)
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
      · exact (ite_eq_left hz).trans (indicator_of_mem (show z∈{z : ℝ×ℝ | z.1<t ∧ z.2<s} from hz)
          (fun z=>((-1:ℝ)^L*K)*term x y w z)).symm
      · exact (ite_eq_right hz).trans (indicator_of_notMem (show z∉{z : ℝ×ℝ | z.1<t ∧ z.2<s} from hz)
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
    filter_upwards [] with a
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with b
    by_cases hab : a<t ∧ b<s
    · simp [E,hab,K,term,W,mul_assoc]
    · simp [E,hab]
  change (∑ y : Y,∑ x : X,∑ w : I,
    (-1:ℝ)^L * (∫ z,effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
      (effectiveLabelPathLifetimes (effectiveSpokeAssemble u v w x y) m r) t s z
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
    have hFac : (∑ y : Y,∑ x : X,∑ w : I, (-1:ℝ)^L*K*term x y w z) =
        ((-1:ℝ)^L*K)*(∑ y : Y,∑ x : X,∑ w : I,term x y w z) := by
      simp_rw [Finset.mul_sum]
    rw [hFac]
    rw [←show _=∑ y : Y,∑ x : X,∑ w : I,term x y w z from
      effective_spoke_unrestricted_path_matrix W _ _ _ p q z.1 z.2 t s u v]
    change _ = K*((effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p t)) *
      effectiveSpokeCentralMatrix m r z.1 z.2 *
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

#print axioms effective_shared_spoke_fixed_length_signed
end
end JSP960.TrueFourCycle
