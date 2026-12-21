module

public import TrueFourCycleEffectiveSignedResourceProxyNativeBaseline
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset
open scoped Classical BigOperators
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T]

/-- The ordinary equation exposes the exact root and real history
derivatives (dummy history slots have exactly zero derivative). -/
theorem effective_proxy_masked_equation_slots (row : E→Finset T) (l r : E→T→E)
    (P K Ψ C : ℝ→E→T→ℝ) (x : ℝ→EffectiveProxyState E T) (t : ℝ)
    (h : HasDerivAt x (effectiveProxyHistoryMask row (effectiveProxyOrdinaryField row l r P K Ψ C t (x t))) t) :
    let L := effectiveProxyOrdinaryOmitted P K t (x t)
    (∀ e, HasDerivAt (fun u=>(x u).1 e)
      (-(∑ q∈row e,(L e q*L (l e q) q*L (r e q) q+Ψ t e q+L e q*C t e q))) t) ∧
    ∀ e q,HasDerivAt (fun u=>(x u).2 e q)
      (if q∈row e then L (l e q) q*L (r e q) q else 0) t := by
  intro L
  let y := effectiveProxyHistoryMask row (effectiveProxyOrdinaryField row l r P K Ψ C t (x t))
  have hf : HasDerivAt (fun u=>(x u).1) y.1 t := by simpa [y] using h.hasFDerivAt.fst.hasDerivAt
  have hg : HasDerivAt (fun u=>(x u).2) y.2 t := by simpa [y] using h.hasFDerivAt.snd.hasDerivAt
  exact ⟨fun e=>(hasDerivAt_pi.mp hf) e,fun e q=>(hasDerivAt_pi.mp ((hasDerivAt_pi.mp hg) e)) q⟩

#print axioms effective_proxy_masked_equation_slots
end
end JSP960.TrueFourCycle
