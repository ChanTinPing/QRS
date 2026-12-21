module

public import TrueFourCycleEffectiveSignedResourceProxyNativeLocalStep
public import TrueFourCycleEffectiveSignedResourceProxyNativeClipped
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

def effectiveProxyNativeZ (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (x : EffectiveProxyState E T) (t : ℝ) : E→ℝ :=
  fun e=>x.1 e/Γ.survive hit e t-1

def effectiveProxyNativeG (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (x : EffectiveProxyState E T) (t : ℝ) : E→T→ℝ :=
  fun e q=>x.2 e q-effectiveProxyPrivateHistory Γ hit t e q

set_option maxHeartbeats 7500000 in
theorem effective_proxy_native_stopped_local (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (x : EffectiveProxyState E T) (P K Ψ C : ℝ→E→T→ℝ)
    (w : E→T→ℝ) {D u ρ p : ℝ} (hD : 0<D) (hu : 0≤u) (hρ : 0≤ρ)
    (hρs : 6*ρ≤1/100)
    (hw : ∀ e q,q∈Γ.offers e→0≤w e q)
    (hwm : ∀ e, (∑ q∈Γ.offers e,w e q)≤21/20)
    (hPriv : let t := effectiveLinkPhysicalTime D u
      let Q := Real.exp (-u)
      ∀ e, Q/2≤ Γ.survive hit e t ∧ Γ.survive hit e t≤(5/4)*Q ∧
      ∀ q,0≤effectiveProxyPrivateHistory Γ hit t e q ∧
        effectiveProxyPrivateHistory Γ hit t e q≤1/16 ∧
        0<Γ.omit hit e q t ∧ Γ.omit hit e q t≤2*Q)
    (hBox : let t := effectiveLinkPhysicalTime D u
      max ‖effectiveProxyNativeZ Γ hit x t‖ ‖effectiveProxyNativeG Γ hit x t‖≤ρ)
    (hP : let t := effectiveLinkPhysicalTime D u
      ∀ e q, |P t e q|/Real.exp (-u)≤(p/D^3)*Real.exp (3*u) ∧
        |P t e q|/Γ.survive hit e t≤ρ/16)
    (hK : let t := effectiveLinkPhysicalTime D u
      ∀ e q,|K t e q|≤t*(p/D^2) ∧ |K t e q|≤ρ/16)
    (hp : 0≤p)
    (hSrc : let t := effectiveLinkPhysicalTime D u
      ∀ L : E→T→ℝ, (∀ e q,0≤L e q ∧ L e q≤2*Real.exp (-u)) →
      ∀ e,(∑ q∈Γ.offers e,|Ψ t e q+L e q*C t e q|)/(D*(Real.exp (-u))^3)≤(p/D^2)*Real.exp (3*u)) :
    let t := effectiveLinkPhysicalTime D u
    let m := fun e=>Γ.survive hit e t
    let M := fun e q=>Γ.omit hit e q t
    let L := effectiveProxyOrdinaryOmitted P K t x
    let z := effectiveProxyNativeZ Γ hit x t
    let g := effectiveProxyNativeG Γ hit x t
    let Z := fun e q=>L e q/M e q-1
    let Y := ‖fun e q=>Z e q-z e‖
    (∀ e q,0≤L e q ∧ L e q≤2*Real.exp (-u)) ∧
    (∀ e,|-(∑ q∈Γ.offers e,w e q*((1+Z e q)*(1+Z (Γ.left e q) q)*(1+Z (Γ.right e q) q)-(1+z e)))-
      (∑ q∈Γ.offers e,(Real.exp (2*u)/D)*((Ψ t e q+L e q*C t e q)/m e))|
      ≤(2*p/D^2)*Real.exp (3*u)+4*Y+(5/2)*‖z‖) ∧
    (∀ e q,|(if q∈Γ.offers e then (Real.exp (2*u)/D)*(M (Γ.left e q) q*M (Γ.right e q) q)*
      ((1+Z (Γ.left e q) q)*(1+Z (Γ.right e q) q)-1) else 0)|≤(12/D)*(‖z‖+Y)) ∧
      Y≤(6*p/D^3)*Real.exp (3*u)+4*‖g‖ := by
  intro t m M L z g Z Y
  have hQ := Real.exp_pos (-u)
  have hM (e : E) : 0 < m e := (by positivity : 0<Real.exp (-u)/2).trans_le (hPriv e).1
  have hza (e : E) : |z e|≤‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z e
  have hga (e : E) (q : T) : |g e q|≤‖g‖ := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (g e) q).trans (norm_le_pi_norm g e)
  have hzaρ (e : E) := (hza e).trans ((le_max_left _ _).trans hBox)
  have hgaρ (e : E) (q : T) := (hga e q).trans ((le_max_right _ _).trans hBox)
  have hdiff (e : E) (q : T) : |Z e q-z e|≤Y := by
    simpa only [Real.norm_eq_abs,Y] using (norm_le_pi_norm (fun q : T=>Z e q-z e) q).trans
      (norm_le_pi_norm (fun e q=>Z e q-z e) e)
  have hmJ (e : E) (q : T) : M e q=m e/(1-effectiveProxyPrivateHistory Γ hit t e q) := by
    exact effective_proxy_private_omitted_quotient Γ hit e q t (by linarith [(hPriv e).2.2 q |>.2.1])
  have hCaps (e : E) (q : T) : 1/2≤1-x.2 e q-K t e q ∧
      0≤L e q ∧ L e q≤2*Real.exp (-u) ∧ |Z e q|≤6*ρ := by
    have F := (hPriv e).2.2 q
    have H := effective_proxy_local_box_readout hQ (hM e) (hPriv e).2.1
      (show ρ≤1/16 by linarith) F.1 F.2.1 (hzaρ e) (hgaρ e q) (hP e q).2 (hK e q).2
    unfold Z
    rw [hmJ e q]
    exact H
  have hL (e : E) (q : T) : 0≤L e q ∧ L e q≤2*Real.exp (-u) :=
    ⟨(hCaps e q).2.1,(hCaps e q).2.2.1⟩
  have hZc (e : E) (q : T) : |Z e q|≤6*ρ := (hCaps e q).2.2.2
  refine ⟨hL,?_,?_,?_⟩
  · intro e
    have h := effective_proxy_native_local_row (Γ.offers e) (w e) (Z e)
      (fun q=>Z (Γ.left e q) q) (fun q=>Z (Γ.right e q) q)
      (fun q=>z (Γ.left e q)) (fun q=>z (Γ.right e q)) (fun q=>Ψ t e q+L e q*C t e q)
      hD (hPriv e).1 (by positivity : 0≤6*ρ) hρs (norm_nonneg _) (norm_nonneg _)
      (hw e) (hwm e) (fun q _=>hZc _ _) (fun q _=>hZc _ _) (fun q _=>hdiff e q)
      (fun q _=>hdiff _ q) (fun q _=>hdiff _ q) (hza e) (fun q _=>hza _)
      (fun q _=>hza _) (hSrc L hL e)
    exact h.trans_eq (by ring)
  · intro e q
    split_ifs with hq
    · exact effective_proxy_native_local_history hD (show 6*ρ≤1 by linarith)
        ((hPriv (Γ.left e q)).2.2 q).2.2.1.le ((hPriv (Γ.left e q)).2.2 q).2.2.2
        ((hPriv (Γ.right e q)).2.2 q).2.2.1.le ((hPriv (Γ.right e q)).2.2 q).2.2.2
        (hZc _ _) (hza _) (hza _) (hdiff _ _) (hdiff _ _)
    · rw [abs_zero]
      positivity
  · apply (pi_norm_le_iff_of_nonneg (show 0≤(6*p/D^3)*Real.exp (3*u)+4*‖g‖ by positivity)).mpr
    intro e
    apply (pi_norm_le_iff_of_nonneg (show 0≤(6*p/D^3)*Real.exp (3*u)+4*‖g‖ by positivity)).mpr
    intro q
    rw [Real.norm_eq_abs]
    have hR : |x.1 e/m e|≤2 := by
      have h := abs_le.mp (hzaρ e)
      exact abs_le.mpr ⟨by have hh := h.1; change -ρ≤x.1 e/m e-1 at hh; linarith,
        by have hh := h.2; change x.1 e/m e-1≤ρ at hh; linarith⟩
    have ho := effective_proxy_local_omission (P:=P t e q) (hM e) ((hPriv e).2.2 q).1
      (lt_of_le_of_lt ((hPriv e).2.2 q).2.1 (by norm_num)) (hCaps e q).1 hR
    have hs := effective_proxy_local_source_history hu hD (show 0≤p/D^2 by positivity)
      (hPriv e).1 (hP e q).1 (hK e q).1
    have he : (4*(p/D^3)+2*(p/D^2)/D)*Real.exp (3*u)=(6*p/D^3)*Real.exp (3*u) := by
      field_simp [hD.ne']; ring
    rw [he] at hs
    change |Z e q-z e|≤_
    have H : Z e q-z e=L e q/M e q-x.1 e/m e := by unfold Z z effectiveProxyNativeZ; ring
    rw [H,hmJ e q]
    have hga' := hga e q
    change |x.2 e q-effectiveProxyPrivateHistory Γ hit t e q|≤‖g‖ at hga'
    change 2*(|P t e q|/m e)+4*|K t e q|≤(6*p/D^3)*Real.exp (3*u) at hs
    exact ho.trans (by linarith only [hs,hga'])

#print axioms effective_proxy_native_stopped_local
end
end JSP960.TrueFourCycle
