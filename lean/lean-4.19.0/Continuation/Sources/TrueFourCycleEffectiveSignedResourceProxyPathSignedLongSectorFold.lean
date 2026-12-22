module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedWordHeadSplit
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSpokeBoundaries
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- The long signed word is exactly four pieces. Split at the two
boundary spokes before interchanging the sums over lengths and words. -/
theorem effective_proxy_signed_word_long_four {L : ℕ} (hL : 0 < L)
    (d₀ d₁ d₂ : ℕ) (μ : Fin L → Measure ℝ)
    (ν : EffectivePathLifeKey L → Measure ℝ) (t s : ℝ) :
    let A := fun k : Fin (L+1) => if ¬effectiveProxySpokeIndexHead L d₀ d₂ k
      then effectiveProxySignedSpokePiece μ ν t s k else 0
    let C := fun j : Fin L => if ¬effectiveProxyFaceIndexHead L d₁ j
      then effectiveProxySignedFacePiece μ ν t s j else 0
    effectiveProxySignedWordCut false d₀ d₁ d₂ μ ν t s =
      (∑ j : Fin (L-1), A ⟨j.val+1,by have := j.isLt; omega⟩) +
      (∑ j,C j) + A 0 + A (Fin.last L) := by
  classical
  intro A C
  unfold effectiveProxySignedWordCut
  simp only [Bool.false_eq_true,ite_false,sum_filter]
  change (∑ k,A k) + (∑ j,C j) = _
  rw [effective_proxy_signed_spoke_boundaries hL A]
  ring

/-- Linear interchange, not a triangle inequality: retain the sum across all
four signed sectors and all retained lengths at the same endpoint. -/
theorem effective_proxy_signed_four_fold {ι : Type*} (S : Finset ι)
    (P : ι → Type*) [∀ L,Fintype (P L)]
    (F A B C E : (L : ι) → P L → ℝ)
    (h : ∀ L∈S,∀ w,F L w = A L w + B L w + C L w + E L w) :
    (∑ L∈S,∑ w,F L w) =
      (∑ L∈S,∑ w,A L w) + (∑ L∈S,∑ w,B L w) +
      (∑ L∈S,∑ w,C L w) + (∑ L∈S,∑ w,E L w) := by
  classical
  calc
    (∑ L∈S,∑ w,F L w) =
        ∑ L∈S,∑ w,(A L w + B L w + C L w + E L w) := by
      apply sum_congr rfl
      intro L hL
      exact sum_congr rfl (fun w _ => h L hL w)
    _ = _ := by simp only [sum_add_distrib]

#print axioms effective_proxy_signed_word_long_four
#print axioms effective_proxy_signed_four_fold
end
end JSP960.TrueFourCycle
