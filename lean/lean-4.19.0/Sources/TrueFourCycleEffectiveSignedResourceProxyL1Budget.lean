module

public import TrueFourCycleEffectiveSignedResourceProxyL1ExactRow
public import TrueFourCycleEffectiveSignedResourceProxyNeutralForcing
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def effectiveProxyL1Forcing (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) (D : ℝ) (α : ℝ→CutEdge g→CutFace T→ℝ)
    (u : ℝ) (Z : CutEdge g→CutFace T→ℝ) (z G : EuclideanSpace ℝ (CutEdge g)) :
    EuclideanSpace ℝ (CutEdge g) :=
  (effectiveMatrixCLM (I:=CutEdge g) (effectiveResourceWeightedMatrix g T hw D α u)) z -
    effectiveProxyGateRawIncrement g T hw D α u Z z - G

theorem effective_proxy_l1_forcing_budget (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) {D r u B : ℝ} (hD : 0<D) (hr : 0≤r) (hr' : r≤1)
    (α : ℝ→CutEdge g→CutFace T→ℝ) (Z : CutEdge g→CutFace T→ℝ)
    (z G : EuclideanSpace ℝ (CutEdge g))
    (hZ : ∀ e q,e∈physicalFace g T hw q→|Z e q|≤r)
    (hα : ∀ e q,e∈physicalFace g T hw q→|α u e q|≤2)
    (hRows : ∀ e : CutEdge g,((edgeHitChoices T e.val).card:ℝ)≤2*D)
    (hG : effectiveResourceL1 G≤B*Real.exp u) :
    let Y := (∑ q : CutFace T,∑ e∈physicalFace g T hw q,|Z e q-z e|)/D
    effectiveResourceL1 (effectiveProxyL1Forcing g T hw D α u Z z G)≤
      B*Real.exp u+24*Y+(36*r)*effectiveResourceL1 z := by
  intro Y
  have hN := effective_proxy_resource_nonlinearity g T hw hD hr hr' α u Z z hZ hα hRows
  exact (effective_proxy_l1_forcing_triangle _ _ _ hN hG).trans_eq (by ring)

theorem effective_proxy_l1_f_field_derivative {E : Type*} [Fintype E]
    (z : ℝ→EuclideanSpace ℝ E) (f : EuclideanSpace ℝ E) (u : ℝ)
    (h : ∀ e,HasDerivAt (fun s=>z s e) (f e) u) :
    HasDerivAt z f u := by
  let A := PiLp.continuousLinearEquiv 2 ℝ (fun _ : E=>ℝ)
  have H := (hasDerivAt_pi.mpr h).hasFDerivAt
  have hD := (A.symm : (E→ℝ)→L[ℝ] EuclideanSpace ℝ E).hasFDerivAt.comp u H
  simpa only [A,Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,one_smul,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using hD.hasDerivAt

#print axioms effective_proxy_l1_forcing_budget
#print axioms effective_proxy_l1_f_field_derivative
end
end JSP960.TrueFourCycle
