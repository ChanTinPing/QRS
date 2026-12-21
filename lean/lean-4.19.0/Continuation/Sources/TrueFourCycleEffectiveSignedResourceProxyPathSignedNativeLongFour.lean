module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedLongSectorFold
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedLongPairReindex
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedLongBoundaryReindex
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact unrestricted long field at a fixed ordered pair. All sectors stay
signed; closing adjacency is not needed until the occupied norm is taken. -/
theorem effective_proxy_signed_native_long_four_reindex
    (m : I → Measure ℝ) (r : I → I → Measure ℝ) (t s : ℝ) (x y : I)
    {n K d₀ d₁ d₂ : ℕ}
    (hS : effectiveProxyMixedRetainedLengths n = Finset.Icc 3 K)
    (hd₀ : 3 ≤ d₀) (hd₁ : 3 ≤ d₁) :
    let S := effectiveProxyMixedRetainedLengths n
    let P (L : ℕ) := {w : Fin (L+1) → I // w 0 = x ∧ w (Fin.last L) = y}
    let μ (L : ℕ) := fun _ : Fin L => clockMeasure
    let A (L : ℕ) (w : P L) := effectiveProxySignedSpokePiece (μ L)
      (effectiveLabelPathLifetimes w.val m r) t s
    let J := effectiveProxySignedBoundaryLengths S d₂
    (∑ L∈S,∑ w : P L,effectiveProxySignedWordCut false d₀ d₁ d₂ (μ L)
      (effectiveLabelPathLifetimes w.val m r) t s) =
      (∑ p∈effectiveProxyTotalLengthPairs K 2 \ (range d₀ ×ˢ range d₀),
        effectiveProxySignedPhysicalSpokePair m r t s x y p.1 p.2) +
      (∑ p∈effectiveProxyTotalLengthPairs K 1 \ (range d₁ ×ˢ range d₁),
        effectiveProxySignedPhysicalFacePair m r t s x y p.1 p.2) +
      (∑ p∈J,∑ w : P (p+1),A (p+1) w 0) +
      (∑ p∈J,∑ w : P (p+1),A (p+1) w (Fin.last (p+1))) := by
  classical
  intro S P μ A J
  let C (L : ℕ) (w : P L) := effectiveProxySignedFacePiece (μ L)
    (effectiveLabelPathLifetimes w.val m r) t s
  have hPos : ∀ L∈S,0 < L := by
    intro L hL
    have hMem : L ∈ effectiveProxyMixedRetainedLengths n := hL
    rw [hS] at hMem
    have hh := (Finset.mem_Icc.mp hMem).1
    omega
  have hPair := effective_proxy_signed_long_pair_reindex m r t s x y
    (d₂:=d₂) hS hd₀ hd₁
  have hBoundary := effective_proxy_signed_long_boundary_reindex m r t s x y S d₂ d₀ hPos
  exact (effective_proxy_signed_four_fold S P
    (fun L w => effectiveProxySignedWordCut false d₀ d₁ d₂ (μ L)
      (effectiveLabelPathLifetimes w.val m r) t s)
    (fun L w => ∑ j : Fin (L-1),
      if ¬effectiveProxySpokeIndexHead L d₀ d₂ ⟨j.val+1,by have := j.isLt; omega⟩
      then A L w ⟨j.val+1,by have := j.isLt; omega⟩ else 0)
    (fun L w => ∑ j,if ¬effectiveProxyFaceIndexHead L d₁ j then C L w j else 0)
    (fun L w => if ¬effectiveProxySpokeIndexHead L d₀ d₂ 0 then A L w 0 else 0)
    (fun L w => if ¬effectiveProxySpokeIndexHead L d₀ d₂ (Fin.last L)
      then A L w (Fin.last L) else 0)
    (fun L hL w => effective_proxy_signed_word_long_four (hPos L hL) d₀ d₁ d₂
      (μ L) (effectiveLabelPathLifetimes w.val m r) t s)).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) hPair.1 hPair.2) hBoundary.2) hBoundary.1)

#print axioms effective_proxy_signed_native_long_four_reindex
end
end JSP960.TrueFourCycle
