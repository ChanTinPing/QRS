module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSpokeBoundaries
public import TrueFourCycleEffectiveSignedResourceProxyPathFullProbeRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

def effectiveProxySignedSpokePiece {L : ℕ}
    (μ : Fin L→Measure ℝ) (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ)
    (k : Fin (L+1)) : ℝ :=
  (-1:ℝ)^L*∫ x,effectiveVertexMeetingMarkKernel (show k.val+(L-k.val)=L by omega)
    ν t s x ∂Measure.pi μ

def effectiveProxySignedFacePiece {L : ℕ}
    (μ : Fin L→Measure ℝ) (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ)
    (j : Fin L) : ℝ :=
  (-1:ℝ)^(L+1)*effectiveProxyProbeProbability μ ν (j.val+1) (j.rev.val+1) t s

/-- At each fixed word, the residual activated sectors are two empty
boundaries, one interior two-clock family, one shared-face family,
and the independent overlap subtraction. Their old signs are exact. -/
theorem effective_proxy_signed_covariance_pieces {L : ℕ} (hL : 0<L)
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (t s : ℝ) :
    let A := effectiveProxySignedSpokePiece μ ν t s
    let C := effectiveProxySignedFacePiece μ ν t s
    effectiveProxyPathCovariance μ ν t s =
      ((A 0+A (Fin.last L))+
        (∑ j : Fin (L-1),A ⟨j.val+1,by have := j.isLt;omega⟩)+
        (∑ j,C j))-effectiveProxySignedIndepOverlap μ ν t s := by
  intro A C
  rw [effective_proxy_path_covariance_sectors_exact]
  have h := effective_proxy_signed_spoke_boundaries hL A
  unfold effectiveProxySignedMainSector
  rw [mul_sum,mul_sum]
  change (∑ k,A k)+(∑ j,C j)-_ = _
  rw [h]

#print axioms effective_proxy_signed_covariance_pieces
end
end JSP960.TrueFourCycle
