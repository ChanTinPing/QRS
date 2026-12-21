module

public import TrueFourCycleEffectiveRelativeCoreAbsorption
@[expose] public section

namespace JSP960.TrueFourCycle
open Set
noncomputable section

/-- A continuous stop guard cannot hit its first boundary if every stopped
segment improves the same guard, including its endpoint. -/
theorem effective_core_continuous_bootstrap {S τ τ' : ℝ}
    (hτ' : τ'<τ) (f : ℝ→ℝ) (hf : Continuous f)
    (h0 : f 0<τ)
    (hImprove : ∀ t∈Icc 0 S,(∀ s∈Icc 0 t,f s≤τ) → f t≤τ') :
    ∀ t∈Icc 0 S,f t≤τ' := by
  have hAll : ∀ t∈Icc 0 S,f t<τ := by
    intro t ht
    by_contra hn
    have hAt : τ≤f t := le_of_not_gt hn
    let E := Icc 0 t ∩ {s | f s=τ}
    have hE : IsClosed {s | f s=τ} := isClosed_eq hf continuous_const
    have hK : IsCompact E := isCompact_Icc.inter_right hE
    have hEn : E.Nonempty := by
      obtain ⟨u,hu,hfU⟩ := (intermediate_value_Icc ht.1 hf.continuousOn)
        (show τ∈Icc (f 0) (f t) from ⟨h0.le,hAt⟩)
      exact ⟨u,hu,hfU⟩
    obtain ⟨m,hm,hMin⟩ := hK.exists_isMinOn hEn continuous_id.continuousOn
    have hPrev : ∀ s∈Icc 0 m,f s≤τ := by
      intro s hs
      by_contra hGt
      have hG : τ<f s := lt_of_not_ge hGt
      obtain ⟨u,hu,hU⟩ := (intermediate_value_Icc hs.1 hf.continuousOn)
        (show τ∈Icc (f 0) (f s) from ⟨h0.le,hG.le⟩)
      have huE : u∈E := ⟨⟨hu.1,hu.2.trans (hs.2.trans hm.1.2)⟩,hU⟩
      have hLe : m≤u := hMin huE
      have hEq : u=s := le_antisymm hu.2 (hs.2.trans hLe)
      rw [hEq] at hU
      exact hG.ne hU.symm
    have hmS : m∈Icc 0 S := ⟨hm.1.1,hm.1.2.trans ht.2⟩
    have hImp := hImprove m hmS hPrev
    exact (not_le_of_gt hτ') (hm.2 ▸ hImp)
  intro t ht
  exact hImprove t ht (fun s hs=>(hAll s ⟨hs.1,hs.2.trans ht.2⟩).le)

#print axioms effective_core_continuous_bootstrap
end
end JSP960.TrueFourCycle

