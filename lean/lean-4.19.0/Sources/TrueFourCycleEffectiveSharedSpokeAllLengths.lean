module

public import TrueFourCycleEffectiveCoupledLimitGeneric
public import TrueFourCycleEffectiveSharedSpokeBoundaryEnvelope
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Filter Set Finset
open scoped BigOperators Topology
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveTwoTimeMeetingTerm (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ×ℝ→Matrix I I ℝ)
    (t s : ℝ) (u v : I) (p : ℕ×ℕ) (z : ℝ×ℝ) : ℝ :=
  if z.1<t ∧ z.2<s then
    (effectiveOperatorMatrix (orderedLinkDyson l z.1 F (fun _=>1) p.1 t)*C z*
      (effectiveOperatorMatrix (orderedLinkDyson r z.2 G (fun _=>1) p.2 s))ᵀ) u v
  else 0

theorem effective_two_time_meeting_coupled_integral_limit
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ×ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    {t s U V H : ℝ} (ht : t≤1) (hs : s≤1) (hU : 0≤U) (hV : 0≤V) (hH : 0≤H)
    (hUF : ∀ z,‖F z‖≤U) (hVG : ∀ z,‖G z‖≤V)
    (hCore : ∀ z∈Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,‖effectiveMatrixCLM (I:=I) (C z)‖≤H)
    (u v : I) :
    Tendsto (fun K : ℕ=>∫ z,∑ p∈effectiveSharedLengthIndex K,
      effectiveTwoTimeMeetingTerm l r F G C t s u v p z ∂effectiveClock.prod effectiveClock) atTop
      (𝓝 (∫ z,if z.1<t ∧ z.2<s then
        (effectiveOperatorMatrix (effectiveOrderedEvolution l z.1 F t)*C z*
          (effectiveOperatorMatrix (effectiveOrderedEvolution r z.2 G s))ᵀ) u v
        else 0 ∂effectiveClock.prod effectiveClock)) := by
  apply effective_coupled_integral_limit_from_rectangles _ _ _ hU hV
    (C:=Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H) (by positivity)
  · intro p
    unfold effectiveTwoTimeMeetingTerm
    apply Measurable.ite ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_snd measurable_const)) _ measurable_const
    let A := fun z : ℝ×ℝ=>effectiveOperatorMatrix (orderedLinkDyson l z.1 F (fun _=>1) p.1 t)
    let B := fun z : ℝ×ℝ=>effectiveOperatorMatrix (orderedLinkDyson r z.2 G (fun _=>1) p.2 s)
    have hA : Continuous A := effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous l F _ hF continuous_const p.1).comp
        (continuous_fst.prodMk continuous_const))
    have hB : Continuous B := effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous r G _ hG continuous_const p.2).comp
        (continuous_snd.prodMk continuous_const))
    have hT : Continuous (fun M : Matrix I I ℝ=>Mᵀ) := by
      exact continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
    exact ((continuous_apply v).comp ((continuous_apply u).comp ((hA.mul hC).mul (hT.comp hB)))).measurable
  · have hMem : ∀ᵐ z ∂effectiveClock.prod effectiveClock,
        z∈Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1 := by
      change ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1)), _
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hMem] with z hz p
    by_cases hz' : z.1<t ∧ z.2<s
    · rw [effectiveTwoTimeMeetingTerm,ite_eq_left hz']
      let P := orderedLinkDyson l z.1 F (fun _=>1) p.1 t
      let Q := orderedLinkDyson r z.2 G (fun _=>1) p.2 s
      have hL (d : Bool) (W : ℝ→EffectiveEucEnd I) (hW : Continuous W)
          {a b c : ℝ} (h : |b-a|≤1) (hc : 0≤c) (hWb : ∀ u,‖W u‖≤c) (j : ℕ) :
          ‖orderedLinkDyson d a W (fun _=>1) j b‖ ≤
            ‖(1:EffectiveEucEnd I)‖*(c^j/(j.factorial:ℝ)) := by
        refine (effective_ordered_dyson_factorial d a W (fun _=>1) hW continuous_const hc hWb
          (fun _=>le_rfl) j b).trans ?_
        rw [←mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hPow : |b-a|^j≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h j
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow
          (mul_nonneg (norm_nonneg _) (pow_nonneg hc _))
      have hP : ‖P‖ ≤ ‖(1:EffectiveEucEnd I)‖*(U^p.1/(p.1.factorial:ℝ)) :=
        hL l F hF (by rw [abs_of_nonneg (sub_nonneg.mpr hz'.1.le)]; linarith [hz.1.1]) hU hUF p.1
      have hQ : ‖Q‖ ≤ ‖(1:EffectiveEucEnd I)‖*(V^p.2/(p.2.factorial:ℝ)) :=
        hL r G hG (by rw [abs_of_nonneg (sub_nonneg.mpr hz'.2.le)]; linarith [hz.2.1]) hV hVG p.2
      change |(effectiveOperatorMatrix P*C z*(effectiveOperatorMatrix Q)ᵀ) u v|≤_
      rw [←effective_operator_matrix_clm (C z),←effective_operator_matrix_adjoint,
        ←effective_operator_matrix_mul,←effective_operator_matrix_mul]
      refine (effective_operator_entry_control _ _ _).trans ?_
      have hh := (norm_mul_le (P*effectiveMatrixCLM (C z)) (star Q)).trans
        (mul_le_mul ((norm_mul_le P _).trans (mul_le_mul hP (hCore z hz)
          (norm_nonneg _) (by positivity))) ((ContinuousLinearMap.adjoint.norm_map Q).le.trans hQ)
          (norm_nonneg _) (by positivity))
      refine (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans ?_
      unfold effectiveFactorialLengthWeight
      exact le_of_eq (by ring)
    · rw [effectiveTwoTimeMeetingTerm,ite_eq_right hz',abs_zero]
      unfold effectiveFactorialLengthWeight
      positivity
  · filter_upwards [] with z
    by_cases hz : z.1<t ∧ z.2<s
    · simp_rw [effectiveTwoTimeMeetingTerm,ite_eq_left hz,Finset.sum_product,←Matrix.sum_apply]
      have hL := effective_signed_arm_matrix_partial_sums l z.1 t F hF hU hUF
      have hR := effective_signed_arm_matrix_partial_sums r z.2 s G hG hV hVG
      have hT : Continuous (fun M : Matrix I I ℝ=>Mᵀ) := by
        exact continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
      have h := (hL.mul (show Tendsto (fun _ : ℕ=>C z) atTop (𝓝 (C z)) from tendsto_const_nhds)).mul
        (hT.continuousAt.tendsto.comp hR)
      have hEntry : Continuous (fun M : Matrix I I ℝ => M u v) :=
        (continuous_apply v).comp (continuous_apply u)
      have h' := hEntry.continuousAt.tendsto.comp h
      simpa only [effective_signed_rectangular_arms,Function.comp_def] using h'
    · simp only [effectiveTwoTimeMeetingTerm,ite_eq_right hz,sum_const_zero]
      exact tendsto_const_nhds

#print axioms effective_two_time_meeting_coupled_integral_limit
end
end JSP960.TrueFourCycle
