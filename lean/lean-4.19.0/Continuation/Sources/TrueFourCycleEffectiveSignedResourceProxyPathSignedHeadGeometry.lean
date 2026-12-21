module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRetainedTotal
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- One finite short-wheel roster suffices for both rectangular
heads and both one-arm boundary heads. A path left in either
two-arm remainder has enough steps for the bare repeat flat loop. -/
theorem effective_proxy_signed_head_geometry
    (s d₀ d₁ d₂ : ℕ) (hs₀ : 2*s≤d₀) (hs₁ : 2*s≤d₁) (hs₂ : 2*s≤d₂) :
    let W := 2*max d₀ (max d₁ d₂)+3
    (∀ p∈range d₀ ×ˢ range d₀,p.1+p.2+2<W) ∧
    (∀ p∈range d₁ ×ˢ range d₁,p.1+p.2+1<W) ∧
    (∀ p<d₂,p+1<W) ∧
    (∀ p : ℕ×ℕ,p∉range d₀ ×ˢ range d₀→2*s≤p.1+p.2+2+1) ∧
    (∀ p : ℕ×ℕ,p∉range d₁ ×ˢ range d₁→2*s≤p.1+p.2+1+1) ∧
    (∀ p≥d₂,2*s≤p+1+1) := by
  intro W
  have hW₀ : 2*d₀+3≤W := by
    unfold W
    have := le_max_left d₀ (max d₁ d₂)
    omega
  have hW₁ : 2*d₁+3≤W := by
    unfold W
    have H := (le_max_left d₁ d₂).trans (le_max_right d₀ (max d₁ d₂))
    omega
  have hW₂ : 2*d₂+3≤W := by
    unfold W
    have H := (le_max_right d₁ d₂).trans (le_max_right d₀ (max d₁ d₂))
    omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have := mem_range.mp h₁
    have := mem_range.mp h₂
    omega
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have := mem_range.mp h₁
    have := mem_range.mp h₂
    omega
  · intro p hp
    omega
  · intro p hp
    by_contra! h
    exact hp (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
  · intro p hp
    by_contra! h
    exact hp (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
  · intro p hp
    omega

#print axioms effective_proxy_signed_head_geometry
end
end JSP960.TrueFourCycle
