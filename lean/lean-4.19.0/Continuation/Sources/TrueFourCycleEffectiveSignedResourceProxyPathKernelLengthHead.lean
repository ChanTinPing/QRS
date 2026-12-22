module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseMeetingFactorial
public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseRectangleLimit
public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedLengthHead
public import TrueFourCycleEffectiveDysonRectangleLimit
public import TrueFourCycleEffectiveDuhamelMatrixIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set Matrix MeasureTheory
open scoped Topology BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Signed or unsigned operators reach the same total-length head
interface.  The left and right starting phases may differ (two
marks) or coincide (one mark); no comparison of their clocks is used. -/
theorem effective_proxy_occupied_dyson_length_head
    (μ : Measure X) [IsFiniteMeasure μ] (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (l r : Bool) (a b : X→ℝ) (C : X→Matrix I I ℝ) (F G : ℝ→EffectiveEucEnd I)
    (ha : Continuous a) (hb : Continuous b) (hC : Continuous C) (hF : Continuous F) (hG : Continuous G)
    {t s U V c H : ℝ} (hU : 0≤U) (hV : 0≤V) (hc : 0≤c) (hH : 0≤H)
    (hFcap : ∀ z,‖F z‖≤c) (hGcap : ∀ z,‖G z‖≤c)
    (hDur : ∀ᵐ z ∂μ,|t-a z|≤U ∧ |s-b z|≤V ∧ ‖effectiveMatrixCLM (I:=I) (C z)‖≤H)
    {K o : ℕ} (hK : o≤K) :
    let S := ((range (K+1) ×ˢ range (K+1)).filter (fun p=>p.1+p.2+o≤K))
    let P (z : X) := effectiveOperatorMatrix (effectiveOrderedEvolution l (a z) F t) *
      C z*(effectiveOperatorMatrix (effectiveOrderedEvolution r (b z) G s))ᵀ
    let Q (p : ℕ×ℕ) (z : X) :=
      effectiveOperatorMatrix (orderedLinkDyson l (a z) F (fun _=>1) p.1 t) *
      C z*(effectiveOperatorMatrix (orderedLinkDyson r (b z) G (fun _=>1) p.2 s))ᵀ
    let B := (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H)*μ.real univ
    effectiveOccupiedAbs M (effectiveEntryIntegral μ P -
      (∑ p∈S,effectiveEntryIntegral μ (Q p))) ≤
      (∑ i,∑ j,M i j) * ((B+1)*(Real.exp (2*c*(U+V))/(2:ℝ)^(K-o+1))) := by
  intro S P Q B
  let D := Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H
  have hD : 0≤D := by unfold D; positivity
  have hB : 0≤B := mul_nonneg hD measureReal_nonneg
  have hBound (i j : I) : ∀ᵐ z ∂μ,∀ p,|Q p z i j|≤D*effectiveFactorialLengthWeight (c*U) (c*V) p := by
    filter_upwards [hDur] with z hz p
    exact effective_proxy_phase_meeting_term_factorial l r F G (C z) hF hG
      hz.1 hz.2.1 hc hc hFcap hGcap hz.2.2 p i j
  have hMeas (p : ℕ×ℕ) : Continuous (Q p) := by
    have hA := effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous l F (fun _=>1) hF continuous_const p.1).comp
        (ha.prodMk (continuous_const (y:=t))))
    have hB := effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous r G (fun _=>1) hG continuous_const p.2).comp
        (hb.prodMk (continuous_const (y:=s))))
    have hT : Continuous (fun A : Matrix I I ℝ=>Aᵀ) :=
      continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
    exact (hA.mul hC).mul (hT.comp hB)
  have hRect (i j : I) (z : X) :
      Tendsto (fun n : ℕ=>∑ p∈range n ×ˢ range n,Q p z i j) atTop (𝓝 (P z i j)) := by
    have hL := effective_signed_arm_matrix_partial_sums l (a z) t F hF hc hFcap
    have hR := effective_signed_arm_matrix_partial_sums r (b z) s G hG hc hGcap
    have hT : Continuous (fun A : Matrix I I ℝ=>Aᵀ) :=
      continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
    have h := (hL.mul (show Tendsto (fun _ : ℕ=>C z) atTop (𝓝 (C z)) from tendsto_const_nhds)).mul
      (hT.continuousAt.tendsto.comp hR)
    have hEntry : Continuous (fun A : Matrix I I ℝ => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have h' := hEntry.continuousAt.tendsto.comp h
    simpa only [Q,P,Function.comp_def,Finset.sum_product,←Matrix.sum_apply,
      effective_signed_rectangular_arms] using h'
  apply effective_proxy_occupied_total_length_head M _ hM _ hK hU hV hc hB
  · intro i j p
    have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun z=>Q p z i j)
      ((hBound i j).mono fun z hz=>by simpa only [Real.norm_eq_abs] using hz p)
    change |∫ z,Q p z i j ∂μ|≤_
    rw [Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    unfold effectiveFactorialLengthWeight B D
    rw [mul_pow,mul_pow,pow_add]
    ring
  · intro i j
    exact effective_proxy_phase_rectangle_integral_limit μ (fun p z=>Q p z i j)
      (fun z=>P z i j) (mul_nonneg hc hU) (mul_nonneg hc hV) hD
      (fun p=>((continuous_apply j).comp ((continuous_apply i).comp (hMeas p))).measurable)
      (hBound i j) (Eventually.of_forall (hRect i j))

#print axioms effective_proxy_occupied_dyson_length_head
end
end JSP960.TrueFourCycle
