module

public import TrueFourCycleEffectiveSignedResourceProxyNativeAnalytic
public import TrueFourCycleEffectiveSignedResourceProxyCoreInputs
@[expose] public section

namespace JSP960.TrueFourCycle
open Set JSP960.BookPrivateCavity
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

theorem effective_proxy_native_full_denominator (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (C : ℝ→E→T→ℝ) (x : ℝ→EffectiveProxyState E T)
    {D p ρ : ℝ} (hD : 0<D) (hp : 0≤p) (hρ : 0≤ρ) (hρ' : ρ≤1/16)
    (hSmall : p/D^2≤1/8)
    (hPriv : EffectiveProxyPrivateData Γ hit D)
    (hCc : ∀ e q,Continuous (fun t=>C t e q))
    (hC : ∀ t∈Icc (0:ℝ) 1,∀ e q,|C t e q|≤p/D^2)
    (hBox : ∀ t∈Icc (0:ℝ) 1,
      max ‖effectiveProxyNativeZ Γ hit (x t) t‖ ‖effectiveProxyNativeG Γ hit (x t) t‖≤ρ/2) :
    ∀ t∈Icc (0:ℝ) 1,
      (∀ e q,1/2≤1-(x t).2 e q-effectiveProxyNeutralSource C t e q) ∧
      ∀ e,|(x t).1 e/Γ.survive hit e t|≤2 := by
  intro t ht
  have H := hBox t ht
  have hP := effective_proxy_private_physical_bounds Γ hit hD hPriv t ht
  have hd := (effective_proxy_dev_iff_box (fun t e=>Γ.survive hit e t)
    (effectiveProxyPrivateHistory Γ hit) t (x t) (show 0≤ρ/2 by positivity) (fun e=>(hP e).1)).mp H
  constructor
  · intro e q
    have hJ := (hP e).2.2 q |>.1
    have hi := (hd.2 e q).2
    have hK := ((effective_proxy_neutral_source_bound C e q ht (hCc e q).continuousOn
      (fun s hs=>hC s hs e q)).trans (mul_le_of_le_one_left (show 0≤p/D^2 by positivity) ht.2)).trans hSmall
    linarith only [hJ,hi,(le_abs_self _).trans hK,hρ']
  · intro e
    have hr := hd.1 e
    have H₁ := (le_div_iff₀ (hP e).1).mpr hr.1
    have H₂ := (div_le_iff₀ (hP e).1).mpr hr.2
    exact abs_le.mpr ⟨by linarith only [H₁,hρ'],by linarith only [H₂,hρ']⟩

#print axioms effective_proxy_native_full_denominator
end
end JSP960.TrueFourCycle
