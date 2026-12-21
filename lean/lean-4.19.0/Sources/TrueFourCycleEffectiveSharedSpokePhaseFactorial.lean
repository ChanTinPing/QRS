module

public import TrueFourCycleEffectiveSharedSpokePhaseSigned
public import TrueFourCycleEffectiveSharedFactorIntegratedTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_spoke_cutoff_finite_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {K : ℕ} (hK : 2≤K)
    (f : (ℕ×ℕ)→X→ℝ) {a b C : ℝ} (ha : 0≤a) (hb : 0≤b) (hC : 0≤C)
    (hInt : ∀ p∈(range K) ×ˢ (range K),Integrable (f p) μ)
    (hF : ∀ᵐ z ∂μ,∀ p∈(range K) ×ˢ (range K),|f p z|≤C*effectiveFactorialLengthWeight a b p) :
    |(∫ z,∑ p∈(range K) ×ˢ (range K),f p z ∂μ) -
      (∫ z,∑ p∈effectiveSharedLengthIndex K,f p z ∂μ)| ≤
      μ.real univ*(C*Real.exp (2*(a+b))/(2:ℝ)^(K-1)) := by
  have hRect := integrable_finset_sum _ hInt
  have hTri : Integrable (fun z=>∑ p∈effectiveSharedLengthIndex K,f p z) μ := by
    apply integrable_finset_sum
    intro p hp
    exact hInt p ((mem_filter.mp hp).1)
  rw [←integral_sub hRect hTri]
  calc
    _ ≤ ∫ z, |(∑ p∈(range K) ×ˢ (range K),f p z) -
        (∑ p∈effectiveSharedLengthIndex K,f p z)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ)
        (fun z=>(∑ p∈(range K) ×ˢ (range K),f p z)-(∑ p∈effectiveSharedLengthIndex K,f p z))
    _ ≤ ∫ _ : X,C*Real.exp (2*(a+b))/(2:ℝ)^(K-1) ∂μ := by
      apply integral_mono_ae (hRect.sub hTri).abs (integrable_const _)
      filter_upwards [hF] with z hz
      exact effective_shared_factor_coupled_tail_scaled K hK (fun p=>f p z) ha hb hC hz
    _ = _ := by simp [integral_const]

theorem effective_single_meeting_factorial_phase
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G)
    {a b t s U V P Q H : ℝ} (ht : |t-a|≤P) (hs : |s-b|≤Q)
    (hU : 0≤U) (hV : 0≤V)
    (hUF : ∀ x,‖F x‖≤U) (hVG : ∀ x,‖G x‖≤V)
    (hCore : ‖effectiveMatrixCLM (I:=I) C‖≤H) (p : ℕ×ℕ) (u v : I) :
    |(effectiveOperatorMatrix (orderedLinkDyson l a F (fun _=>1) p.1 t) * C *
      (effectiveOperatorMatrix (orderedLinkDyson r b G (fun _=>1) p.2 s))ᵀ) u v| ≤
      (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H) *
      effectiveFactorialLengthWeight (U*P) (V*Q) p := by
  let A := orderedLinkDyson l a F (fun _=>1) p.1 t
  let B := orderedLinkDyson r b G (fun _=>1) p.2 s
  let M := effectiveMatrixCLM (I:=I) C
  let w : ℝ := ‖(1 : EffectiveEucEnd I)‖
  have hw : 0≤w := norm_nonneg _
  have hP : 0≤P := (abs_nonneg _).trans ht
  have hQ : 0≤Q := (abs_nonneg _).trans hs
  have hH : 0≤H := (norm_nonneg _).trans hCore
  have bound (e : Bool) (K : ℝ→EffectiveEucEnd I) (hK : Continuous K)
      (x y c d : ℝ) (hc : 0≤c) (hComb : ∀ z, ‖K z‖≤c) (hx : |y-x|≤d) (i : ℕ) :
      ‖orderedLinkDyson e x K (fun _=>1) i y‖ ≤ w*((c*d)^i/(i.factorial:ℝ)) := by
    refine (effective_ordered_dyson_factorial e x K (fun _=>1) hK continuous_const
      hc hComb (fun _=>le_rfl) i y).trans ?_
    rw [←mul_div_assoc,mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx i) (mul_nonneg hw (pow_nonneg hc _))
  have hA := bound l F hF a t U P hU hUF ht p.1
  have hB := bound r G hG b s V Q hV hVG hs p.2
  change |(effectiveOperatorMatrix A*C*(effectiveOperatorMatrix B)ᵀ) u v|≤_
  rw [←effective_operator_matrix_clm C,←effective_operator_matrix_adjoint,
    ←effective_operator_matrix_mul,←effective_operator_matrix_mul]
  refine (effective_operator_entry_control _ _ _).trans ?_
  have hMul : ‖A*M*star B‖ ≤ (w*((U*P)^p.1/(p.1.factorial:ℝ)))*H*
      (w*((V*Q)^p.2/(p.2.factorial:ℝ))) := by
    exact (norm_mul_le _ _).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hA hCore (norm_nonneg _) (by positivity)))
        ((ContinuousLinearMap.adjoint.norm_map B).le.trans hB)
        (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left hMul (Real.sqrt_nonneg _)).trans ?_
  unfold effectiveFactorialLengthWeight w
  exact le_of_eq (by ring)

#print axioms effective_spoke_cutoff_finite_measure
#print axioms effective_single_meeting_factorial_phase
end
end JSP960.TrueFourCycle
