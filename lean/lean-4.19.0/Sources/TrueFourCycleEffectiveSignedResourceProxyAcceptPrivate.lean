module

public import TrueFourCycleEffectiveSignedResourceProxyNativeWindow
public import TrueFourCycleEffectiveSignedResourceProxyActualPrivate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 3800000 in
theorem effective_proxy_accepted_private_data {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let D := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ), Tendsto C.depthMap atTop (𝓝 K) ∧
        EffectiveProxyPrivateData C (extendMap K) D := by
  filter_upwards [effective_proxy_actual_private_inputs ha haε hv hvε] with N h
  intro r i g hg D T hw C
  obtain ⟨K,hK,hp,hD,_,hBounds⟩ := h r i g hg
  refine ⟨K,hK,continuous_extendMap K,hp,?_,?_⟩
  · intro u hu e
    have H := hBounds u hu e
    have hQ : 0≤Real.exp (-u) := Real.exp_nonneg _
    exact ⟨(by linarith only [hQ] : Real.exp (-u)/2≤(31/32)*Real.exp (-u)).trans H.1,
      H.2.1.trans (by linarith only [hQ]),H.2.2.1⟩
  · intro u hu e
    have H := hBounds u hu e
    have hW (q : CutFace T) : effectiveResourceClampedWeight C K D u e q/D =
        let t := effectiveLinkPhysicalTime D u
        let M := fun f q=>C.omit (extendMap K) f q t
        Real.exp (2*u)/D*(M e q*M (C.left e q) q*M (C.right e q) q/C.survive (extendMap K) e t) := by
      unfold effectiveResourceClampedWeight
      rw [min_eq_right hu.2,max_eq_right hu.1]
      unfold effectiveCoreTriangleWeight privateOmittedTriple
      change Real.exp (2*u)*(C.omit (extendMap K) e q (degreeGateTime D u)*
        (C.omit (extendMap K) (C.left e q) q (degreeGateTime D u)*
          C.omit (extendMap K) (C.right e q) q (degreeGateTime D u))/C.survive (extendMap K) e (degreeGateTime D u))/D=_
      simp only [effectiveLinkPhysicalTime,degreeGateTime,div_eq_mul_inv]
      ring
    exact ⟨fun q hq=>by simpa only [←hW q] using H.2.2.2.1 q hq,
      by simpa only [←hW] using H.2.2.2.2⟩

#print axioms effective_proxy_accepted_private_data
end
end JSP960.TrueFourCycle
