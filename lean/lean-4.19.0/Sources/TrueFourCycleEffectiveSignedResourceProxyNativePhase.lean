module

public import TrueFourCycleEffectiveSignedResourceProxyEquationSlots
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

set_option maxHeartbeats 4400000 in
theorem effective_proxy_native_phase_rows (C : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (P K Ψ B : ℝ→E→T→ℝ) (x : ℝ→EffectiveProxyState E T)
    (hh : ∀ e q,Continuous (hit e q)) (hp : C.pairedOnUnit hit)
    {D u : ℝ} (hD : 0<D)
    (ht : effectiveLinkPhysicalTime D u∈Set.Ioo 0 1)
    (hm : ∀ e,C.survive hit e (effectiveLinkPhysicalTime D u)≠0)
    (hM : ∀ e q,C.omit hit e q (effectiveLinkPhysicalTime D u)≠0)
    (hd : let t := effectiveLinkPhysicalTime D u
      HasDerivAt x (effectiveProxyHistoryMask C.offers
        (effectiveProxyOrdinaryField C.offers C.left C.right P K Ψ B t (x t))) t) :
    let t := effectiveLinkPhysicalTime D u
    let m := C.survive hit
    let M := fun e q=>C.omit hit e q t
    let L := effectiveProxyOrdinaryOmitted P K t (x t)
    let z := fun u e=>(x (effectiveLinkPhysicalTime D u)).1 e/m e (effectiveLinkPhysicalTime D u)-1
    let Z := fun e q=>L e q/M e q-1
    let w := fun e q=>Real.exp (2*u)/D*(M e q*M (C.left e q) q*M (C.right e q) q/m e t)
    let H := fun e q=>Real.exp (2*u)/D*((Ψ t e q+L e q*B t e q)/m e t)
    (∀ e,HasDerivAt (fun v=>z v e)
      (-(∑ q∈C.offers e,w e q*((1+Z e q)*(1+Z (C.left e q) q)*(1+Z (C.right e q) q)-(1+z u e)))
       -(∑ q∈C.offers e,H e q)) u) ∧
    ∀ e q,HasDerivAt (fun v=>(x (effectiveLinkPhysicalTime D v)).2 e q-
      effectiveProxyPrivateHistory C hit (effectiveLinkPhysicalTime D v) e q)
      (if q∈C.offers e then
        Real.exp (2*u)/D*(M (C.left e q) q*M (C.right e q) q)*
          ((1+Z (C.left e q) q)*(1+Z (C.right e q) q)-1) else 0) u := by
  intro t m M L z Z w H
  obtain ⟨hr,hI⟩ := effective_proxy_masked_equation_slots C.offers C.left C.right P K Ψ B x t hd
  constructor
  · intro e
    have hms := private_survive_hasDerivAt C hit hh hp e ht
    have hms' : HasDerivAt (m e) (-(∑ q∈C.offers e,M e q*M (C.left e q) q*M (C.right e q) q)) t := by
      simpa only [m,M,t,privateOmittedTriple,mul_assoc] using hms
    have hr' : HasDerivAt (fun v=>(x v).1 e)
        (-(∑ q∈C.offers e,(L e q*L (C.left e q) q*L (C.right e q) q+(Ψ t e q+L e q*B t e q)))) t := by
      simpa only [L,add_assoc] using hr e
    have F := effective_proxy_phase_ratio_derivative (C.offers e) (fun v=>(x v).1 e) (m e)
      (M e) (fun q=>M (C.left e q) q) (fun q=>M (C.right e q) q) (L e)
      (fun q=>L (C.left e q) q) (fun q=>L (C.right e q) q)
      (fun q=>Ψ t e q+L e q*B t e q) hD (hm e)
      (fun q _=>hM e q) (fun q _=>hM _ q) (fun q _=>hM _ q) hr' hms'
    have hR (a q) : 1+Z a q=L a q/M a q := by unfold Z; ring
    have hz' : 1+z u e=(x t).1 e/m e t := by unfold z t; ring
    simpa only [hR,hz',w,H,z] using F
  · intro e q
    have hJ := effective_proxy_private_history_deriv C hit hh hp e q ht
    have hT := effective_link_physical_time_deriv D u hD
    have H₁ := ((hI e q).sub hJ).comp u hT
    change HasDerivAt (fun v => (x (effectiveLinkPhysicalTime D v)).2 e q -
      effectiveProxyPrivateHistory C hit (effectiveLinkPhysicalTime D v) e q) _ u at H₁
    convert H₁ using 1
    by_cases hq : q∈C.offers e
    · simp only [ite_eq_left hq,L,M,Z]
      have hl : M (C.left e q) q≠0 := hM _ _
      have hr : M (C.right e q) q≠0 := hM _ _
      change Real.exp (2*u)/D*(M (C.left e q) q*M (C.right e q) q)*
        ((1+(L (C.left e q) q/M (C.left e q) q-1))*
         (1+(L (C.right e q) q/M (C.right e q) q-1))-1) =
        (L (C.left e q) q*L (C.right e q) q-M (C.left e q) q*M (C.right e q) q)*
          (Real.exp (2*u)/D)
      field_simp [hD.ne',hl,hr]; ring
    · simp [hq]

#print axioms effective_proxy_native_phase_rows
end
end JSP960.TrueFourCycle
