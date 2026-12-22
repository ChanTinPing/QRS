module

public import TrueFourCycleEffectiveDysonPartialBound
public import TrueFourCycleEffectiveDysonJointClock
public import TrueFourCycleEffectiveSharedFactorClippedWalk
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Filter Set Finset
open scoped BigOperators Topology
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_operator_entry_control (T : EffectiveEucEnd I) (u v : I) :
    |effectiveOperatorMatrix T u v|≤Real.sqrt (Fintype.card I : ℝ)*‖T‖ := by
  apply le_trans _ (effective_operator_matrix_column_spectral T v)
  unfold columnAbs
  exact Finset.single_le_sum (f:=fun i=>|effectiveOperatorMatrix T i v|)
    (fun i _=>abs_nonneg _) (mem_univ u)

/-- The exponential bound is used for dominated convergence on the
finite physical interval, not as the final signed estimate.
After the limit, the signed polylogarithmic norm applies. -/
theorem effective_signed_meeting_integrated_limit
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    {t s U V H : ℝ} (ht : t≤1) (hs : s≤1) (hU : 0≤U) (hV : 0≤V) (hH : 0≤H)
    (hUF : ∀ z,‖F z‖≤U) (hVG : ∀ z,‖G z‖≤V)
    (hCore : ∀ z∈Ioc (0:ℝ) 1,‖effectiveMatrixCLM (I:=I) (C z)‖≤H) (u v : I) :
    Tendsto (fun K : ℕ=>∫ z, if z<t ∧ z<s then
      (∑ i∈range K,∑ j∈range K,
       effectiveOperatorMatrix (orderedLinkDyson l z F (fun _=>1) i t) *
         C z *
         (effectiveOperatorMatrix (orderedLinkDyson r z G (fun _=>1) j s))ᵀ) u v
        else 0 ∂effectiveClock) atTop
      (𝓝 (∫ z, if z<t ∧ z<s then
        (effectiveOperatorMatrix (effectiveOrderedEvolution l z F t) * C z *
          (effectiveOperatorMatrix (effectiveOrderedEvolution r z G s))ᵀ) u v
        else 0 ∂effectiveClock)) := by
  let P := ‖(1 : EffectiveEucEnd I)‖*Real.exp U
  let Q := ‖(1 : EffectiveEucEnd I)‖*Real.exp V
  let Y := fun K z => ∑ i∈range K, orderedLinkDyson l z F (fun _=>1) i t
  let Z := fun K z => ∑ j∈range K, orderedLinkDyson r z G (fun _=>1) j s
  let M := fun z=>effectiveMatrixCLM (I:=I) (C z)
  let w := Real.sqrt (Fintype.card I : ℝ)*(P*H*Q)
  have hw : 0≤w := by dsimp [w,P,Q]; positivity
  have hY (K : ℕ) : Continuous (Y K) := by
    apply continuous_finsetSum
    intro i _
    exact (effective_ordered_dyson_joint_continuous l F _ hF continuous_const i).comp
      (continuous_id.prodMk continuous_const)
  have hZ (K : ℕ) : Continuous (Z K) := by
    apply continuous_finsetSum
    intro j _
    exact (effective_ordered_dyson_joint_continuous r G _ hG continuous_const j).comp
      (continuous_id.prodMk continuous_const)
  have hM : Continuous M := (effective_matrix_clm_continuous (I:=I)).comp hC
  have hSum (K : ℕ) (z : ℝ) :
      (∑ i∈range K,∑ j∈range K,
        effectiveOperatorMatrix (orderedLinkDyson l z F (fun _=>1) i t)*C z*
          (effectiveOperatorMatrix (orderedLinkDyson r z G (fun _=>1) j s))ᵀ) =
      effectiveOperatorMatrix (Y K z*M z*star (Z K z)) := by
    rw [effective_signed_rectangular_arms]
    unfold Y Z
    rw [effective_operator_matrix_mul,effective_operator_matrix_mul,effective_operator_matrix_adjoint,
      effective_operator_matrix_sum,effective_operator_matrix_sum,effective_operator_matrix_clm]
  refine tendsto_integral_of_dominated_convergence (fun _=>w) ?_
    (integrable_const w) ?_ ?_
  · intro K
    apply Measurable.aestronglyMeasurable
    apply Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_lt measurable_id measurable_const)) _ measurable_const
    simp_rw [hSum]
    have hStar : Continuous (fun z=>star (Z K z)) := effectiveRealAdjoint.continuous.comp (hZ K)
    exact ((effectiveOpEntryCLM u v).continuous.comp (((hY K).mul hM).mul hStar)).measurable
  · intro K
    have hSupp : ∀ᵐ z ∂effectiveClock, z∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hSupp] with z hz
    by_cases htz : z<t ∧ z<s
    · rw [ite_eq_left htz,hSum,Real.norm_eq_abs]
      have ht' : |t-z|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr htz.1.le)]; linarith [hz.1]
      have hs' : |s-z|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr htz.2.le)]; linarith [hz.1]
      have hYu := (effective_ordered_dyson_partial_norm l z t F hF hU hUF K).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht' hU]))
          (norm_nonneg _))
      have hZv := (effective_ordered_dyson_partial_norm r z s G hG hV hVG K).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hs' hV]))
          (norm_nonneg _))
      have hPQ : ‖Y K z*M z*star (Z K z)‖≤P*H*Q := by
        exact (norm_mul_le _ _).trans
          (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hYu (hCore z hz) (norm_nonneg _) (by dsimp [P]; positivity)))
            ((ContinuousLinearMap.adjoint.norm_map (Z K z)).le.trans hZv)
            (norm_nonneg _) (by dsimp [P]; positivity))
      exact (effective_operator_entry_control _ _ _).trans
        (mul_le_mul_of_nonneg_left hPQ (Real.sqrt_nonneg _))
    · simpa only [ite_eq_right htz,norm_zero] using hw
  · filter_upwards [] with z
    by_cases htz : z<t ∧ z<s
    · simp only [ite_eq_left htz]
      have h := effective_signed_meeting_rectangle_limit l r z t s F G (C z) hF hG hU hV hUF hVG
      exact ((continuous_apply v).continuousAt.tendsto.comp
        ((continuous_apply u).continuousAt.tendsto.comp h))
    · simp only [ite_eq_right htz]
      exact tendsto_const_nhds

#print axioms effective_signed_meeting_integrated_limit
end
end JSP960.TrueFourCycle
