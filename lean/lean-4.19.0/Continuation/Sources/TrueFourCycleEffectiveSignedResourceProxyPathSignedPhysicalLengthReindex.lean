module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhysicalPairReindex
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveProxySignedPhysicalSpokePair
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (t s : ℝ) (x y : I) (p q : ℕ) : ℝ :=
  let L := EffectiveSpokePathLength p q
  ∑ w : {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y},(-1:ℝ)^L *
    ∫ z,effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
      (effectiveLabelPathLifetimes w.val m r) t s z ∂Measure.pi (fun _ : Fin L=>clockMeasure)

def effectiveProxySignedPhysicalFacePair
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (t s : ℝ) (x y : I) (p q : ℕ) : ℝ :=
  let L := p+q+1
  let j : Fin L := ⟨p,by dsimp [L];omega⟩
  ∑ w : {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y},(-1:ℝ)^(L+1) *
    effectiveFixedSharedJoint j w.val m r t s

/-- Exact all-length endpoint reindex before deleting the fixed
rectangular head. It exposes exactly the same finite pair sums
consumed by the measured signed phase formulae. -/
theorem effective_proxy_signed_physical_length_reindex
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (t s : ℝ) (x y : I)
    (K : ℕ) (S : Finset ℕ) (hS : S⊆range (K+1)) :
    let P (L : ℕ) := {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y}
    let μ (L : ℕ) := fun _ : Fin L=>clockMeasure
    let A (L : ℕ) (w : P L) := effectiveProxySignedSpokePiece (μ L)
      (effectiveLabelPathLifetimes w.val m r) t s
    let C (L : ℕ) (w : P L) := effectiveProxySignedFacePiece (μ L)
      (effectiveLabelPathLifetimes w.val m r) t s
    ((∑ L∈S,∑ w : P L,∑ j : Fin (L-1),A L w ⟨j.val+1,by have := j.isLt;omega⟩)=
      ∑ p∈(effectiveProxyTotalLengthPairs K 2).filter (fun p=>p.1+p.2+2∈S),
        effectiveProxySignedPhysicalSpokePair m r t s x y p.1 p.2) ∧
    ((∑ L∈S,∑ w : P L,∑ j,C L w j)=
      ∑ p∈(effectiveProxyTotalLengthPairs K 1).filter (fun p=>p.1+p.2+1∈S),
        effectiveProxySignedPhysicalFacePair m r t s x y p.1 p.2) := by
  intro P μ A C
  have H := effective_proxy_signed_length_selection K S hS
    (effectiveProxySignedPhysicalSpokePair m r t s x y) (effectiveProxySignedPhysicalFacePair m r t s x y)
  constructor
  · rw [←H.1]
    refine sum_congr rfl fun L _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun j _=>?_
    exact effective_proxy_signed_spoke_endpoint_pair_reindex m r t s x y j
  · rw [←H.2]
    refine sum_congr rfl fun L _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun j _=>?_
    exact effective_proxy_signed_face_endpoint_pair_reindex m r t s x y j

#print axioms effective_proxy_signed_physical_length_reindex
end
end JSP960.TrueFourCycle
