module

public import TrueFourCycleEffectiveSignedResourceProxyNativeAnalyticDeriv
public import TrueFourCycleEffectiveSignedResourceProxyL1Operator
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Matrix NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology Interval BigOperators
noncomputable section

/-- The remaining effective roster input. Signed cancellation is
inside each genuine resource row. Mixed covariance is absolute before
summing physical incidences, with both sources on the same clocks. -/
structure EffectiveProxyGlobalSource (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) (hit : CutEdge g→CutFace T→ℝ→ℝ)
    (D B N A : ℝ) (Ψ : ℝ→ℝ→CutEdge g→CutFace T→ℝ) (C : ℝ→CutEdge g→CutFace T→ℝ) : Prop where
  signed : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),
    let Γ := physicalCatalog g T hw
    let t := effectiveLinkPhysicalTime D u
    (∑ e,|∑ q∈Γ.offers e,(Real.exp (2*u)/D)*
      ((Ψ t t e q+Γ.omit hit e q t*C t e q)/Γ.survive hit e t)|)≤B*Real.exp u
  neutral : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),
    let Γ := physicalCatalog g T hw
    let t := effectiveLinkPhysicalTime D u
    (∑ e,∑ q∈Γ.offers e,|(Real.exp (2*u)/D)*
      ((Γ.omit hit e q t*C t e q)/Γ.survive hit e t)|)≤N*Real.exp (2*u)
  mixed : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),
    let t := effectiveLinkPhysicalTime D u
    (∑ q : CutFace T,∑ e∈physicalFace g T hw q,
      ((∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Real.exp (-u)*|C s e q|)/Real.exp (-u)))/D
        ≤A*Real.exp (2*u)/D

/-- This is continuity of the actual conditional incidence field,
not an invocation of a fresh-clock product model. -/
theorem effective_proxy_canonical_chart_weight (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) (D : ℝ) (K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ))
    (u : ℝ) (hu : u∈Set.Icc 0 (degreeGateNormHorizon D)) (e : CutEdge g) (q : CutFace T) :
    let Γ := physicalCatalog g T hw
    let t := effectiveLinkPhysicalTime D u
    let hit := extendMap K
    let M := fun f q=>Γ.omit hit f q t
    D⁻¹*effectiveResourceClampedWeight Γ K D u e q=
      Real.exp (2*u)/D*(M e q*M (Γ.left e q) q*M (Γ.right e q) q/Γ.survive hit e t) := by
  intro Γ t hit M
  unfold effectiveResourceClampedWeight
  rw [min_eq_right hu.2,max_eq_right hu.1]
  unfold effectiveCoreTriangleWeight privateOmittedTriple
  simp only [t,hit,M,effectiveLinkPhysicalTime,degreeGateTime,div_eq_mul_inv]
  ring

#print axioms effective_proxy_canonical_chart_weight
end
end JSP960.TrueFourCycle
