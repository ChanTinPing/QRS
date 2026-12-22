module

public import TrueFourCycleEffectiveSignedResourceProxyPathKernelLengthHead
public import TrueFourCycleEffectiveSignedPrefixTwoArmOrdered
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- This exact closed interval is the support of the sole shared
named mark. The cutoff offset is one physical central face. -/
theorem effective_proxy_one_clock_length_head
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (F : ℝ→EffectiveEucEnd I) (C : ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hC : Continuous C)
    {U V c H : ℝ} (hU : 0≤U) (hV : 0≤V) (hc : 0≤c) (hH : 0≤H)
    (hFcap : ∀ z,‖F z‖≤c)
    (hCore : ∀ z∈Icc 0 (min U V),‖effectiveMatrixCLM (I:=I) (C z)‖≤H)
    {K : ℕ} (hK : 1≤K) :
    let S := ((range (K+1) ×ˢ range (K+1)).filter (fun p=>p.1+p.2+1≤K))
    let μ := volume.restrict (Icc 0 (min U V))
    let L := effectiveEntryIntegral μ (fun z=>effectiveArmTotal F false z U *
      C z*(effectiveArmTotal F false z V)ᵀ)
    let Q (p : ℕ×ℕ) := effectiveEntryIntegral μ (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p.1 U) *
      C z*(effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p.2 V))ᵀ)
    let B := (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H)*min U V
    effectiveOccupiedAbs M (L-(∑ p∈S,Q p)) ≤
      (∑ i,∑ j,M i j)*((B+1)*(Real.exp (2*c*(U+V))/(2:ℝ)^(K-1+1))) := by
  intro S μ L Q B
  let G := Icc (0:ℝ) (min U V)
  let : IsFiniteMeasure μ :=
    (isFiniteMeasure_restrict (μ:=volume) (s:=G)).mpr isCompact_Icc.measure_lt_top.ne
  have hDur : ∀ᵐ z ∂μ,|U-z|≤U ∧ |V-z|≤V ∧ ‖effectiveMatrixCLM (I:=I) (C z)‖≤H := by
    have hAE : ∀ᵐ z ∂μ,z∈G := ae_restrict_mem measurableSet_Icc
    filter_upwards [hAE] with z hz
    have hzU := hz.2.trans (min_le_left U V)
    have hzV := hz.2.trans (min_le_right U V)
    exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hzU)]; linarith [hz.1],
      by rw [abs_of_nonneg (sub_nonneg.mpr hzV)]; linarith [hz.1],hCore z hz⟩
  have hMass : μ.real univ=min U V := by
    unfold μ Measure.real
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal (le_min hU hV)]
  have h := effective_proxy_occupied_dyson_length_head μ M hM false false id id C F F
    continuous_id continuous_id hC hF hF hU hV hc hH hFcap hFcap hDur hK
  simpa only [S,L,Q,B,id_eq,hMass,effectiveArmTotal] using h

#print axioms effective_proxy_one_clock_length_head
end
end JSP960.TrueFourCycle
