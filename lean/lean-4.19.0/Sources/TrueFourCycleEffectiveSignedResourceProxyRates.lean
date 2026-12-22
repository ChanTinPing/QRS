module

public import TrueFourCycleEffectiveSignedResourceProxyNativeStopLocal
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

variable {E T : Type*} [DecidableEq T]

def effectiveProxyRateRoot (Γ : Catalog (E:=E) (T:=T))
    (z : ℝ→E→ℝ) (Z w H : ℝ→E→T→ℝ) (u : ℝ) (e : E) : ℝ :=
  -(∑ q∈Γ.offers e,w u e q*((1+Z u e q)*(1+Z u (Γ.left e q) q)*(1+Z u (Γ.right e q) q)-(1+z u e)))
  -(∑ q∈Γ.offers e,H u e q)

def effectiveProxyRateHistory (Γ : Catalog (E:=E) (T:=T))
    (Z M : ℝ→E→T→ℝ) (D u : ℝ) (e : E) (q : T) : ℝ :=
  if q∈Γ.offers e then
    (Real.exp (2*u)/D)*(M u (Γ.left e q) q*M u (Γ.right e q) q)*
      ((1+Z u (Γ.left e q) q)*(1+Z u (Γ.right e q) q)-1)
  else 0

omit [DecidableEq T] in
theorem effective_proxy_rate_root_cont (Γ : Catalog (E:=E) (T:=T))
    (z : ℝ→E→ℝ) (Z w H : ℝ→E→T→ℝ) (A : Set ℝ)
    (hz : ∀ e,ContinuousOn (fun u=>z u e) A)
    (hZ : ∀ e q,ContinuousOn (fun u=>Z u e q) A)
    (hw : ∀ e q,ContinuousOn (fun u=>w u e q) A)
    (hH : ∀ e q,ContinuousOn (fun u=>H u e q) A) :
    ∀ e,ContinuousOn (fun u=>effectiveProxyRateRoot Γ z Z w H u e) A := by
  intro e
  unfold effectiveProxyRateRoot
  refine ((continuousOn_finsetSum _ fun q _=>?_).neg).sub (continuousOn_finsetSum _ fun q _=>hH e q)
  exact (hw e q).mul
    ((((continuousOn_const.add (hZ e q)).mul (continuousOn_const.add (hZ (Γ.left e q) q))).mul
      (continuousOn_const.add (hZ (Γ.right e q) q))).sub (continuousOn_const.add (hz e)))

theorem effective_proxy_rate_history_cont (Γ : Catalog (E:=E) (T:=T))
    (Z M : ℝ→E→T→ℝ) (D : ℝ) (A : Set ℝ)
    (hZ : ∀ e q,ContinuousOn (fun u=>Z u e q) A)
    (hM : ∀ e q,ContinuousOn (fun u=>M u e q) A) :
    ∀ e q,ContinuousOn (fun u=>effectiveProxyRateHistory Γ Z M D u e q) A := by
  intro e q
  by_cases hq : q∈Γ.offers e
  · simp only [effectiveProxyRateHistory,ite_eq_left hq]
    have hE : Continuous (fun u : ℝ=>Real.exp (2*u)/D) := by fun_prop
    exact (hE.continuousOn.mul ((hM (Γ.left e q) q).mul (hM (Γ.right e q) q))).mul
      (((continuousOn_const.add (hZ (Γ.left e q) q)).mul (continuousOn_const.add (hZ (Γ.right e q) q)))
        |>.sub continuousOn_const)
  · simp [effectiveProxyRateHistory,hq,continuousOn_const]

#print axioms effective_proxy_rate_root_cont
#print axioms effective_proxy_rate_history_cont
end
end JSP960.TrueFourCycle
