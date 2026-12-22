module

public import TrueFourCycleEffectiveSignedResourceProxyPathKernelLengthHead
public import TrueFourCycleEffectiveSignedPrefixTwoArmOrdered
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two arrival marks occupy the product of their own phase
intervals. The path length includes precisely two central faces. -/
theorem effective_proxy_two_clock_length_head
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (F : ℝ→EffectiveEucEnd I) (C : ℝ×ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hC : Continuous C)
    {U V c H : ℝ} (hU : 0≤U) (hV : 0≤V) (hc : 0≤c) (hH : 0≤H)
    (hFcap : ∀ z,‖F z‖≤c)
    (hCore : ∀ z∈Icc 0 U ×ˢ Icc 0 V,‖effectiveMatrixCLM (I:=I) (C z)‖≤H)
    {K : ℕ} (hK : 2≤K) :
    let S := ((range (K+1) ×ˢ range (K+1)).filter (fun p=>p.1+p.2+2≤K))
    let μ := volume.restrict (Icc 0 U ×ˢ Icc 0 V)
    let L := effectiveEntryIntegral μ (fun z=>effectiveArmTotal F false z.1 U *
      C z*(effectiveArmTotal F false z.2 V)ᵀ)
    let Q (p : ℕ×ℕ) := effectiveEntryIntegral μ (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p.1 U) *
      C z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) p.2 V))ᵀ)
    let B := (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H)*(U*V)
    effectiveOccupiedAbs M (L-(∑ p∈S,Q p)) ≤
      (∑ i,∑ j,M i j)*((B+1)*(Real.exp (2*c*(U+V))/(2:ℝ)^(K-2+1))) := by
  intro S μ L Q B
  let G := Icc (0:ℝ) U ×ˢ Icc (0:ℝ) V
  let : IsFiniteMeasure μ :=
    (isFiniteMeasure_restrict (μ:=volume) (s:=G)).mpr
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
  have hDur : ∀ᵐ z ∂μ,|U-z.1|≤U ∧ |V-z.2|≤V ∧ ‖effectiveMatrixCLM (I:=I) (C z)‖≤H := by
    have hAE : ∀ᵐ z ∂μ,z∈G := ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hAE] with z hz
    exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hz.1.2)]; linarith [hz.1.1],
      by rw [abs_of_nonneg (sub_nonneg.mpr hz.2.2)]; linarith [hz.2.1],hCore z hz⟩
  have hMass : μ.real univ=U*V := by
    unfold μ Measure.real
    rw [Measure.restrict_apply_univ,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
    simp only [Real.volume_Icc,sub_zero,ENNReal.toReal_mul,ENNReal.toReal_ofReal hU,
      ENNReal.toReal_ofReal hV]
  have h := effective_proxy_occupied_dyson_length_head μ M hM false false Prod.fst Prod.snd C F F
    continuous_fst continuous_snd hC hF hF hU hV hc hH hFcap hFcap hDur hK
  simpa only [S,L,Q,B,hMass,effectiveArmTotal] using h

#print axioms effective_proxy_two_clock_length_head
end
end JSP960.TrueFourCycle
