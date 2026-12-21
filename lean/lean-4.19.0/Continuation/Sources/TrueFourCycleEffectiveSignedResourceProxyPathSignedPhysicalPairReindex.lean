module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedLengthSelection
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCovariancePieces
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSpokeFiniteEntry
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedFaceFiniteEntry
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The right arm length from the finite interior index is exactly
its reversal plus its own central link. The same physical word is
transported, not padded by an extra port. -/
theorem effective_proxy_signed_spoke_endpoint_pair_reindex
    {I : Type*} [Fintype I] [DecidableEq I]
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (t s : ℝ) (x y : I) {L : ℕ} (j : Fin (L-1)) :
    let p := j.val
    let q := j.rev.val
    let d := EffectiveSpokePathLength p q
    let k : Fin (L+1) := ⟨j.val+1,by have := j.isLt;omega⟩
    (∑ w : {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y},
      effectiveProxySignedSpokePiece (fun _ : Fin L=>clockMeasure)
        (effectiveLabelPathLifetimes w.val m r) t s k) =
    (∑ w : {w : Fin (d+1)→I // w 0=x ∧ w (Fin.last d)=y},(-1:ℝ)^d *
      ∫ z,effectiveVertexMeetingMarkKernel (show p+1+(q+1)=d from rfl)
        (effectiveLabelPathLifetimes w.val m r) t s z ∂Measure.pi (fun _ : Fin d=>clockMeasure)) := by
  intro p q d k
  have hd : p+1+(q+1)=L := by
    dsimp [p,q]
    have hj := j.isLt
    have hr := Fin.val_rev j
    omega
  have hLen (n a b : ℕ) (h : a+1+(b+1)=n) :
      (∑ w : {w : Fin (n+1)→I // w 0=x ∧ w (Fin.last n)=y},(-1:ℝ)^n *
        ∫ z,effectiveVertexMeetingMarkKernel h
          (effectiveLabelPathLifetimes w.val m r) t s z ∂Measure.pi (fun _ : Fin n=>clockMeasure)) =
      (∑ w : {w : Fin (a+1+(b+1)+1)→I // w 0=x ∧ w (Fin.last (a+1+(b+1)))=y},
         (-1:ℝ)^(a+1+(b+1)) *
         ∫ z,effectiveVertexMeetingMarkKernel (show a+1+(b+1)=a+1+(b+1) from rfl)
           (effectiveLabelPathLifetimes w.val m r) t s z ∂Measure.pi (fun _ : Fin (a+1+(b+1))=>clockMeasure)) := by
    cases h
    rfl
  refine (Eq.trans ?_ (hLen L p q hd))
  refine sum_congr rfl fun w _=>?_
  unfold effectiveProxySignedSpokePiece
  have hk : k.val=p+1 := rfl
  have hq : L-k.val=q+1 := by rw [hk];omega
  have hKernel (w₀ : EffectivePathLifeKey L→Measure ℝ) (z : Fin L→ℝ)
      {b₁ b₂ : ℕ} (hb : b₁=b₂) (h₁ : p+1+b₁=L) (h₂ : p+1+b₂=L) :
      effectiveVertexMeetingMarkKernel h₁ w₀ t s z=effectiveVertexMeetingMarkKernel h₂ w₀ t s z := by
    subst b₂
    rfl
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z=>hKernel _ z hq _ _

/-- The shared face index uses one central link, with each
scheduled probe including its own observation of that same mark. -/
theorem effective_proxy_signed_face_endpoint_pair_reindex
    {I : Type*} [Fintype I] [DecidableEq I]
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (t s : ℝ) (x y : I) {L : ℕ} (j : Fin L) :
    let p := j.val
    let q := j.rev.val
    let d := p+q+1
    let i : Fin d := ⟨p,by omega⟩
    (∑ w : {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y},
      effectiveProxySignedFacePiece (fun _ : Fin L=>clockMeasure)
        (effectiveLabelPathLifetimes w.val m r) t s j) =
    (∑ w : {w : Fin (d+1)→I // w 0=x ∧ w (Fin.last d)=y},(-1:ℝ)^(d+1) *
      effectiveFixedSharedJoint i w.val m r t s) := by
  intro p q d i
  have hd : p+q+1=L := by
    dsimp [p,q]
    have hj := j.isLt
    have hr := Fin.val_rev j
    omega
  have hIr : i.rev.val=q := by
    rw [Fin.val_rev]
    dsimp [i,d]
    omega
  have hChart :
      (∑ w : {w : Fin (d+1)→I // w 0=x ∧ w (Fin.last d)=y},(-1:ℝ)^(d+1) *
        effectiveFixedSharedJoint i w.val m r t s) =
      (∑ w : {w : Fin (d+1)→I // w 0=x ∧ w (Fin.last d)=y},(-1:ℝ)^(d+1) *
        effectiveProxyProbeProbability (fun _ : Fin d=>clockMeasure)
          (effectiveLabelPathLifetimes w.val m r) (p+1) (q+1) t s) := by
    refine sum_congr rfl fun w _=>?_
    unfold effectiveFixedSharedJoint effectiveProxyProbeProbability
    rw [hIr]
  rw [hChart]
  have hLeft :
      (∑ w : {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y},
          effectiveProxySignedFacePiece (fun _ : Fin L=>clockMeasure)
            (effectiveLabelPathLifetimes w.val m r) t s j) =
      (∑ w : {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y},(-1:ℝ)^(L+1) *
          effectiveProxyProbeProbability (fun _ : Fin L=>clockMeasure)
            (effectiveLabelPathLifetimes w.val m r) (p+1) (q+1) t s) := by rfl
  rw [hLeft]
  let total (n : ℕ) :=
    ∑ w : {w : Fin (n+1)→I // w 0=x ∧ w (Fin.last n)=y}, (-1:ℝ)^(n+1) *
      effectiveProxyProbeProbability (fun _ : Fin n=>clockMeasure)
        (effectiveLabelPathLifetimes w.val m r) (p+1) (q+1) t s
  change total L = total d
  exact congrArg total hd.symm

#print axioms effective_proxy_signed_spoke_endpoint_pair_reindex
#print axioms effective_proxy_signed_face_endpoint_pair_reindex
end
end JSP960.TrueFourCycle
