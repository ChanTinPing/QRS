module

public import TrueFourCycleEffectiveSignedResourceProxyMaskedConstruct
public import TrueFourCycleEffectiveSignedResourceProxyDerivative
public import TrueFourCycleEffectiveRelativeCoreDrift
public import BookPrivateCavityPositive
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

variable {E T : Type*} [DecidableEq T]

def effectiveProxyPrivateHistory (C : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (t : ℝ) (e : E) (q : T) : ℝ :=
  if q∈C.offers e then hit e q t else 0

theorem effective_proxy_private_history_zero (C : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (hp : C.pairedOnUnit hit) :
    effectiveProxyPrivateHistory C hit 0=0 := by
  funext e q
  simp [effectiveProxyPrivateHistory,hp.hit_zero]

theorem effective_proxy_private_root_zero (C : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (hp : C.pairedOnUnit hit) :
    (fun e=>C.survive hit e 0)=(fun _=>1) := by
  funext e
  simp [Catalog.survive,hp.hit_zero]

theorem effective_proxy_private_history_continuous (C : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (hh : ∀ e q,Continuous (hit e q)) (e : E) (q : T) :
    Continuous (fun t=>effectiveProxyPrivateHistory C hit t e q) := by
  by_cases hq : q∈C.offers e
  · simpa [effectiveProxyPrivateHistory,hq] using hh e q
  · simp [effectiveProxyPrivateHistory,hq,continuous_const]

theorem effective_proxy_private_history_deriv (C : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (hh : ∀ e q,Continuous (hit e q)) (hp : C.pairedOnUnit hit)
    (e : E) (q : T) {t : ℝ} (ht : t∈Set.Ioo 0 1) :
    HasDerivAt (fun u=>effectiveProxyPrivateHistory C hit u e q)
      (if q∈C.offers e then C.omit hit (C.left e q) q t*C.omit hit (C.right e q) q t else 0) t := by
  by_cases hq : q∈C.offers e
  · simpa [effectiveProxyPrivateHistory,hq] using
      paired_hit_hasDerivAt_local C hit hh e q t (pairedOnUnit.eventually_eq hp e q ht)
  · simpa [effectiveProxyPrivateHistory,hq] using hasDerivAt_const t (0:ℝ)

theorem effective_proxy_private_omitted_quotient (C : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (e : E) (q : T) (t : ℝ)
    (hd : 1-effectiveProxyPrivateHistory C hit t e q≠0) :
    C.omit hit e q t=C.survive hit e t/(1-effectiveProxyPrivateHistory C hit t e q) := by
  by_cases hq : q∈C.offers e
  · rw [survive_eq_mul_omit C hit hq]
    simp only [effectiveProxyPrivateHistory,hq,ite_true] at hd ⊢
    field_simp [hd]
  · simp [effectiveProxyPrivateHistory,hq,Catalog.omit,Catalog.survive,erase_eq_of_notMem]

#print axioms effective_proxy_private_history_deriv
#print axioms effective_proxy_private_omitted_quotient
end
end JSP960.TrueFourCycle
