module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedIntegralCut
public import TrueFourCycleEffectiveSharedSpokeDyson
public import TrueFourCycleEffectiveDysonRectangleLimit
public import TrueFourCycleEffectiveMixedNativeSpokeFaceJoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two-clock signed finite arm-truncation estimate on exactly the
same phase rectangle and matrix used by the native shared-spoke
operator. The additive tail prefactor is explicit for later actual
host normalization. -/
theorem effective_proxy_signed_two_clock_cut
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (F : ℝ→EffectiveEucEnd I) (C : ℝ×ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hC : Continuous C)
    {U V c H : ℝ} (hU : 0≤U) (hV : 0≤V) (hc : 0≤c) (hH : 0≤H)
    (hFcap : ∀ z,‖F z‖≤c)
    (hCore : ∀ z∈Icc 0 U ×ˢ Icc 0 V,‖effectiveMatrixCLM (I:=I) (C z)‖≤H)
    (K k : ℕ) (hK : 2*(k+1)+2≤K) :
    let d := k+1
    let μ := volume.restrict (Icc 0 U ×ˢ Icc 0 V)
    let Q (p : ℕ×ℕ) := effectiveEntryIntegral μ (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p.1 U) *
      C z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) p.2 V))ᵀ)
    let B := (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H)*(U*V)
    effectiveOccupiedAbs M (∑ p∈effectiveProxyTotalLengthPairs K 2\(range d ×ˢ range d),Q p) ≤
      effectiveNativeMixedSpokeScore F M C k U V +
      (∑ i,∑ j,M i j)*((B+1)*(Real.exp (2*c*(U+V))/(2:ℝ)^(K-2+1))) := by
  intro d μ Q B
  have hCompact : IsCompact (Icc (0:ℝ) U ×ˢ Icc (0:ℝ) V) := isCompact_Icc.prod isCompact_Icc
  have hTr : Continuous (fun A : Matrix I I ℝ=>Aᵀ) :=
    continuous_pi fun i=>continuous_pi fun j=>(continuous_apply i).comp (continuous_apply j)
  have hFull (u v : I) :
      Integrable (fun z : ℝ×ℝ=>
      (effectiveArmTotal F false z.1 U*C z*(effectiveArmTotal F false z.2 V)ᵀ) u v) μ := by
    have hArm := effective_arm_total_joint_continuous F hF false hc hFcap
    have hL := hArm.comp (continuous_fst.prodMk (continuous_const : Continuous (fun _ : ℝ×ℝ=>U)))
    have hR := hTr.comp (hArm.comp (continuous_snd.prodMk
      (continuous_const : Continuous (fun _ : ℝ×ℝ=>V))))
    exact ((continuous_apply v).comp ((continuous_apply u).comp ((hL.mul hC).mul hR))).continuousOn.integrableOn_compact hCompact
  have hI (p : ℕ×ℕ) (_hp : p∈range d ×ˢ range d) (u v : I) :
      Integrable (fun z : ℝ×ℝ=>
      (effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p.1 U)*
      C z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) p.2 V))ᵀ) u v) μ := by
    have hArmL := effective_ordered_dyson_joint_continuous false F (fun _=>1) hF continuous_const p.1
    have hArmR := effective_ordered_dyson_joint_continuous false F (fun _=>1) hF continuous_const p.2
    have hL := effective_operator_matrix_continuous.comp (hArmL.comp (continuous_fst.prodMk
      (continuous_const : Continuous (fun _ : ℝ×ℝ=>U))))
    have hR := hTr.comp (effective_operator_matrix_continuous.comp (hArmR.comp
      (continuous_snd.prodMk (continuous_const : Continuous (fun _ : ℝ×ℝ=>V)))))
    exact ((continuous_apply v).comp ((continuous_apply u).comp ((hL.mul hC).mul hR))).continuousOn.integrableOn_compact hCompact
  refine effective_proxy_signed_integral_cut μ M hM F C Prod.fst Prod.snd U V
    K 2 d hK _ _ hFull hI le_rfl ?_
  exact effective_proxy_two_clock_length_head M hM F C hF hC hU hV hc hH hFcap hCore (by omega : 2≤K)

#print axioms effective_proxy_signed_two_clock_cut
end
end JSP960.TrueFourCycle
