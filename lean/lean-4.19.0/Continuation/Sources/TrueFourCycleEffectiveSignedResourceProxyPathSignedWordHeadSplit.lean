module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSelectors
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

def effectiveProxySignedWordCut {L : ℕ} (head : Bool) (d₀ d₁ d₂ : ℕ)
    (μ : Fin L→Measure ℝ) (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) : ℝ :=
  let A := (univ : Finset (Fin (L+1))).filter (fun k=>
    if head then effectiveProxySpokeIndexHead L d₀ d₂ k else ¬effectiveProxySpokeIndexHead L d₀ d₂ k)
  let B := (univ : Finset (Fin L)).filter (fun j=>
    if head then effectiveProxyFaceIndexHead L d₁ j else ¬effectiveProxyFaceIndexHead L d₁ j)
  (∑ k∈A,effectiveProxySignedSpokePiece μ ν t s k)+
    (∑ j∈B,effectiveProxySignedFacePiece μ ν t s j)

/-- Separate a fixed rectangular/one-arm head once. The short object
can be estimated in absolute value only on induced wheels. The long
object still retains the full signed two-arm word sum, and the
independent subtracted overlap remains its own positive bill. -/
theorem effective_proxy_signed_word_head_split {L : ℕ}
    (d₀ d₁ d₂ : ℕ)
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (t s : ℝ) :
    effectiveProxyPathCovariance μ ν t s=
      effectiveProxySignedWordCut true d₀ d₁ d₂ μ ν t s+
      effectiveProxySignedWordCut false d₀ d₁ d₂ μ ν t s-
      effectiveProxySignedIndepOverlap μ ν t s := by
  classical
  rw [effective_proxy_path_covariance_sectors_exact]
  unfold effectiveProxySignedMainSector effectiveProxySignedWordCut
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [mul_sum,mul_sum]
  have hA := sum_filter_add_sum_filter_not (univ : Finset (Fin (L+1)))
    (effectiveProxySpokeIndexHead L d₀ d₂) (effectiveProxySignedSpokePiece μ ν t s)
  have hB := sum_filter_add_sum_filter_not (univ : Finset (Fin L))
    (effectiveProxyFaceIndexHead L d₁) (effectiveProxySignedFacePiece μ ν t s)
  unfold effectiveProxySignedSpokePiece at hA
  unfold effectiveProxySignedFacePiece at hB
  rw [←hA, ←hB, add_add_add_comm]
  rfl

#print axioms effective_proxy_signed_word_head_split
end
end JSP960.TrueFourCycle
