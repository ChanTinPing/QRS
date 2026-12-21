module

public import TrueFourCycleEffectiveSignedResourceProxyTetraIntegratedWinner
public import TrueFourCycleEffectiveSignedResourceProxyTetraBracketContinuous
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section

/-- The unconditioned shared exterior spoke has its ordinary survival
curve P. The other factors R,S in these earlier rival reads may include
conditional seed factors; they need only lie in [0,1]. This uses one
copy of P evaluated at the larger time, not independent copies. -/
theorem effective_proxy_tetra_exact_winner
    {D u : ℝ} (hD : 0<D) (hu : 0≤u)
    (hT : effectiveLinkPhysicalTime D u≤1)
    (M P R S : ℝ→ℝ) (hMc : Continuous M) (hPc : Continuous P)
    (hRc : Continuous R) (hSc : Continuous S)
    (hM : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),
      0≤M x ∧ M x≤4*effectiveProxySafeProfile D x^2)
    (hP : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),P x∈Icc (0:ℝ) 1)
    (hPq : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),P x≤2*effectiveProxySafeProfile D x)
    (hR : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),R x∈Icc (0:ℝ) 1)
    (hS : ∀ x∈Icc 0 (effectiveLinkPhysicalTime D u),S x∈Icc (0:ℝ) 1)
    (hMon : AntitoneOn P (Icc 0 (effectiveLinkPhysicalTime D u))) :
    let t:=effectiveLinkPhysicalTime D u
    let Z:=fun x=>1-effectiveProxyTetraRival1 P R x-effectiveProxyTetraRival1 P S x+
        effectiveProxyTetraRival2 P R S x
    let w:=∫ x in (0:ℝ)..t,M x*Z x
    let b:=∫ x in (0:ℝ)..t,M x
    b≤4*u/D ∧ 0≤w ∧ w≤b ∧ |w-b|≤16*Real.exp u/D^2 := by
  intro t Z w b
  apply effective_proxy_tetra_integrated_winner hD hu M Z R S P P hMc
    (effective_proxy_tetra_bracket_continuous P R S hPc hRc hSc) hRc hSc hPc hPc
    hM hR hS (fun x hx=>⟨(hP x hx).1,hPq x hx⟩) (fun x hx=>⟨(hP x hx).1,hPq x hx⟩)
  intro x hx
  have hs : Icc 0 x ⊆ Icc 0 t := fun _ hy=>⟨hy.1,hy.2.trans hx.2⟩
  obtain ⟨_,_,_,_,_,_,hz₀,hz₁,hzR⟩ := effective_proxy_tetra_rival_bracket P R S
    ⟨hx.1,hx.2.trans hT⟩ hPc hRc hSc
    (fun y hy=>hP y (hs hy)) (fun y hy=>hR y (hs hy))
    (fun y hy=>hS y (hs hy)) (hMon.mono hs)
  exact ⟨hz₀,hz₁,hzR⟩

#print axioms effective_proxy_tetra_exact_winner
end
end JSP960.TrueFourCycle

