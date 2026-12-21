module

public import TrueFourCycleEffectiveSignedResourceProxyL1Budget
public import TrueFourCycleEffectiveSignedResourceProxyL1Operator
public import TrueFourCycleEffectiveSignedResourceProxyL1AuxBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Matrix Finset MeasureTheory NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Interval
noncomputable section

set_option maxHeartbeats 5300000 in
/-- Conditional deterministic link from (7), the physical (14) field,
and signed/mixed global source bounds to (20). Coordinate comparison
does not change the normalization of the adjacent neutral term. -/
theorem effective_proxy_l1_charted_endpoint (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) {D S δ P r A B : ℝ}
    (hD : 0<D) (hS : 0≤S) (hP : 0≤P) (hδ : 0≤δ)
    (hr : 0≤r) (hr₁ : r≤1) (hB : 0≤B)
    (hsmall : (384/D)≤1/2 ∧ P*(36*r+4*δ)+2*P*24*(384/D)≤1/2)
    (hRows : ∀ e : CutEdge g,((edgeHitChoices T e.val).card:ℝ)≤2*D)
    (hFix : ∀ u∈Set.Icc 0 S,‖exp ℝ ((-u) • physicalTransition g T hw D)‖≤P)
    (α : ℝ→CutEdge g→CutFace T→ℝ)
    (hα : ∀ e q,Continuous (fun u=>α u e q))
    (hαBand : ∀ u e q,e∈physicalFace g T hw q→|α u e q-1|≤δ)
    (hαCap : ∀ u∈Set.Icc 0 S,∀ e q,e∈physicalFace g T hw q→|α u e q|≤2)
    (z G : ℝ→EuclideanSpace ℝ (CutEdge g)) (Z : ℝ→CutEdge g→CutFace T→ℝ)
    (hz : Continuous z) (hG : Continuous G) (hzc : z 0=0)
    (hZc : ∀ e q,Continuous (fun u=>Z u e q))
    (hZ : ∀ u∈Set.Icc 0 S,∀ e q,e∈physicalFace g T hw q→|Z u e q|≤r)
    (hDeriv : ∀ u∈Set.Ioo 0 S,∀ e,HasDerivAt (fun v=>z v e)
      (-(effectiveProxyGateRawIncrement g T hw D α u (Z u) (z u)) e-(G u) e) u)
    (hForce : ∀ u∈Set.Icc 0 S,effectiveResourceL1 (G u)≤ B*Real.exp u)
    (hHist : let Y := fun u=>(∑ q : CutFace T,∑ e∈physicalFace g T hw q,|Z u e q-z u e|)/D
      ∀ u∈Set.Icc 0 S,Y u≤A*Real.exp u+(384/D)*∫ v in (0:ℝ)..u,effectiveResourceL1 (z v)+Y v) :
    ∀ u∈Set.Icc 0 S,effectiveResourceL1 (z u)≤2*P*(B+48*A)*Real.exp u := by
  let F := resourceOpEuclidean (physicalTransition g T hw D)
  let W := fun u=>effectiveMatrixCLM (I:=CutEdge g) (effectiveResourceWeightedMatrix g T hw D α u)
  let raw := fun u=>effectiveProxyGateRawIncrement g T hw D α u (Z u) (z u)
  let f := fun u=>effectiveProxyL1Forcing g T hw D α u (Z u) (z u) (G u)
  let Y := fun u=>(∑ q : CutFace T,∑ e∈physicalFace g T hw q,|Z u e q-z u e|)/D
  have hC (e : CutEdge g) : ((edgeHitChoices T e.val).card:ℝ)/D≤2 :=
    (div_le_iff₀ hD).mpr (hRows e)
  have hOp := effective_proxy_column_operator_inputs g T hw hD (by norm_num : (0:ℝ)≤2)
    hδ hC hFix α hα hαBand
  have hW : Continuous W := hOp.1
  have hz' : ∀ e,Continuous (fun u=>z u e) := fun e=>(PiLp.proj (𝕜:=ℝ) 2 (fun _ : CutEdge g=>ℝ) e).continuous.comp hz
  have hRaw : Continuous raw := by
    unfold raw effectiveProxyGateRawIncrement
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : CutEdge g=>ℝ)).symm.continuous.comp
    apply continuous_pi
    intro e
    apply continuous_finset_sum
    intro q _
    split_ifs
    · refine (continuous_const.mul (hα e q)).mul ?_
      apply Continuous.sub _ (continuous_const.add (hz' e))
      exact continuous_finset_prod _ (fun j _=>continuous_const.add (hZc j q))
    · exact continuous_const
  have hf : Continuous f := ((hW.clm_apply hz).sub hRaw).sub hG
  have hY : Continuous Y := by
    unfold Y
    refine (continuous_finset_sum _ fun q _=>continuous_finset_sum _ fun e _=>((hZc e q).sub (hz' e)).abs).div_const D
  have hY₀ (u : ℝ) (_ : u∈Set.Icc 0 S) : 0≤Y u :=
    div_nonneg (sum_nonneg fun q _=>sum_nonneg fun e _=>abs_nonneg _) hD.le
  have hDer (u : ℝ) (hu : u∈Set.Ioo 0 S) : HasDerivAt z (f u-W u (z u)) u := by
    have H : f u-W u (z u)=-raw u-G u := by
      change W u (z u)-raw u-G u-W u (z u)=-raw u-G u
      abel
    rw [H]
    apply effective_proxy_l1_f_field_derivative
    intro e
    simpa only [PiLp.sub_apply,PiLp.neg_apply,raw] using hDeriv u hu e
  have hF (u : ℝ) (hu : u∈Set.Icc 0 S) :
      effectiveResourceL1 (f u)≤B*Real.exp u+24*Y u+(36*r)*effectiveResourceL1 (z u) :=
    effective_proxy_l1_forcing_budget g T hw hD hr hr₁ α (Z u) (z u) (G u) (hZ u hu) (hαCap u hu)
      hRows (hForce u hu)
  have hK (u : ℝ) (hu : u∈Set.Icc 0 S) (j : CutEdge g) :
      columnAbs (effectiveOperatorMatrix (exp ℝ ((-u) • F))) j≤P := hOp.2.1 u hu j
  have hE (u : ℝ) (_ : u∈Set.Icc 0 S) (j : CutEdge g) :
      columnAbs (effectiveOperatorMatrix (W u-F)) j≤4*δ := by
    simpa only [show (2:ℝ)*2=4 by norm_num] using hOp.2.2 u j
  have H := effective_resource_forced_proxy_endpoint F W z f hW hf hz hzc hS hP
    (by norm_num : (0:ℝ)≤24) (show 0≤36*r by positivity) (show 0≤384/D by positivity) hB
    (show 0≤4*δ by positivity) hsmall.1 hsmall.2 hDer hK hE Y hY hY₀ hHist hF
  simpa only [show (2:ℝ)*24=48 by norm_num] using H

#print axioms effective_proxy_l1_charted_endpoint
end
end JSP960.TrueFourCycle
