module

public import TrueFourCycleEffectiveSignedResourceProxyPhysicalL1
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem effective_proxy_native_roots_bounded {E T : Type*}
    [Fintype E] [Fintype T] [DecidableEq E] [DecidableEq T]
    (Γ : Catalog (E:=E) (T:=T)) (m : E→T→ℝ→ℝ)
    (x : ℝ→EffectiveProxyState E T) {D ρ : ℝ} (hD : 0<D)
    (hρ : 0≤ρ) (hρ' : ρ≤1/16) (hPriv : EffectiveProxyPrivateData Γ m D)
    (hBox : ∀ t∈Icc (0:ℝ) 1,
      max ‖effectiveProxyNativeZ Γ m (x t) t‖ ‖effectiveProxyNativeG Γ m (x t) t‖≤ρ/2) :
    ∀ t∈Icc (0:ℝ) 1,∀ e,(x t).1 e∈Icc 0 (2*effectiveLinkPhysicalProfile D t) := by
  intro t ht e
  obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hD ht
  let s := effectiveLinkPhysicalTime D u
  let m₀ := Γ.survive m e s
  have hm (f : E) : 0<Γ.survive m f s :=
    (effective_proxy_private_physical_bounds Γ m hD hPriv s ht f).1
  have hB := (effective_proxy_dev_iff_box (fun t e=>Γ.survive m e t)
    (effectiveProxyPrivateHistory Γ m) s (x s) (show 0≤ρ/2 by positivity) hm).mp (hBox s ht)
  have hL : (1-ρ/2)*m₀≤(x s).1 e := (hB.1 e).1
  have hU : (x s).1 e≤(1+ρ/2)*m₀ := (hB.1 e).2
  have hm₁ : m₀≤(5/4)*Real.exp (-u) := (hPriv.bounds u hu e).2.1
  have hP : effectiveLinkPhysicalProfile D s=Real.exp (-u) :=
    effective_link_physical_profile_time D u hD
  refine ⟨(mul_nonneg (by linarith) (hm e).le).trans hL,?_⟩
  rw [hP]
  exact hU.trans ((mul_le_mul (show (1:ℝ)+ρ/2≤3/2 by linarith) hm₁ (hm e).le
    (by positivity)).trans (by nlinarith only [Real.exp_pos (-u)]))

#print axioms effective_proxy_native_roots_bounded
end
end JSP960.TrueFourCycle

