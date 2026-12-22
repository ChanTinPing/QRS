module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedWordHeadSplit
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- The short wheels and long repeat bounds are required only on the actual
supports of their masks. This pays no correction at a dormant length. -/
theorem effective_proxy_signed_word_cut_zero {L : ℕ} (hL : 0<L)
    (d₀ d₁ d₂ d : ℕ) (hd₀ : 2*d≤d₀) (hd₁ : 2*d≤d₁) (hd₂ : 2*d≤d₂)
    (μ : Fin L → Measure ℝ) (ν : EffectivePathLifeKey L → Measure ℝ) (t s : ℝ) :
    let W := 2*max d₀ (max d₁ d₂)+3
    (W≤L → effectiveProxySignedWordCut true d₀ d₁ d₂ μ ν t s=0) ∧
    (L+1<2*d → effectiveProxySignedWordCut false d₀ d₁ d₂ μ ν t s=0) := by
  classical
  intro W
  obtain ⟨h₁,h₂,h₃,h₄⟩ := effective_proxy_signed_selector_geometry L d₀ d₁ d₂ d hL hd₀ hd₁ hd₂
  constructor
  · intro hW
    unfold effectiveProxySignedWordCut
    simp only [ite_true, sum_filter]
    have hA (k : Fin (L+1)) : ¬effectiveProxySpokeIndexHead L d₀ d₂ k :=
      fun hk => (not_lt_of_ge hW) (h₁ k hk)
    have hB (j : Fin L) : ¬effectiveProxyFaceIndexHead L d₁ j :=
      fun hj => (not_lt_of_ge hW) (h₂ j hj)
    simp [hA,hB]
  · intro hW
    unfold effectiveProxySignedWordCut
    simp only [Bool.false_eq_true,ite_false,sum_filter]
    have hA (k : Fin (L+1)) : effectiveProxySpokeIndexHead L d₀ d₂ k :=
      by
        by_contra hk
        exact (not_le_of_gt hW) (h₃ k hk)
    have hB (j : Fin L) : effectiveProxyFaceIndexHead L d₁ j :=
      by
        by_contra hj
        exact (not_le_of_gt hW) (h₄ j hj)
    simp [hA,hB]

#print axioms effective_proxy_signed_word_cut_zero
end
end JSP960.TrueFourCycle
