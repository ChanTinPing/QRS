module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSelectors
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Actual retained interior completed after removing the same fixed
rectangle as the native signed phase estimate. No graph labels are
dropped in this exact reindex; inducedness is handled separately. -/
theorem effective_proxy_signed_long_pair_reindex
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (t s : ℝ) (x y : I)
    {n K d₀ d₁ d₂ : ℕ}
    (hS : effectiveProxyMixedRetainedLengths n=Finset.Icc 3 K)
    (hd₀ : 3≤d₀) (hd₁ : 3≤d₁) :
    let S := effectiveProxyMixedRetainedLengths n
    let P (L : ℕ) := {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y}
    let μ (L : ℕ) := fun _ : Fin L=>clockMeasure
    let A (L : ℕ) (w : P L) := effectiveProxySignedSpokePiece (μ L)
      (effectiveLabelPathLifetimes w.val m r) t s
    let C (L : ℕ) (w : P L) := effectiveProxySignedFacePiece (μ L)
      (effectiveLabelPathLifetimes w.val m r) t s
    ((∑ L∈S,∑ w : P L,∑ j : Fin (L-1),
      if ¬effectiveProxySpokeIndexHead L d₀ d₂ ⟨j.val+1,by have := j.isLt;omega⟩
      then A L w ⟨j.val+1,by have := j.isLt;omega⟩ else 0)=
      ∑ p∈effectiveProxyTotalLengthPairs K 2\(range d₀ ×ˢ range d₀),
        effectiveProxySignedPhysicalSpokePair m r t s x y p.1 p.2) ∧
    ((∑ L∈S,∑ w : P L,∑ j,if ¬effectiveProxyFaceIndexHead L d₁ j then C L w j else 0)=
      ∑ p∈effectiveProxyTotalLengthPairs K 1\(range d₁ ×ˢ range d₁),
        effectiveProxySignedPhysicalFacePair m r t s x y p.1 p.2) := by
  classical
  intro S P μ A C
  let F (p q : ℕ) := if (p,q)∉range d₀ ×ˢ range d₀ then
    effectiveProxySignedPhysicalSpokePair m r t s x y p q else 0
  let G (p q : ℕ) := if (p,q)∉range d₁ ×ˢ range d₁ then
    effectiveProxySignedPhysicalFacePair m r t s x y p q else 0
  have hK : S⊆range (K+1) := by
    intro L hL
    apply Finset.mem_range.mpr
    have hS' : S = Finset.Icc 3 K := hS
    have := (Finset.mem_Icc.mp (hS' ▸ hL)).2
    omega
  have H := effective_proxy_signed_length_selection K S hK F G
  have hΛ₀ := effective_proxy_signed_pairs_native_long (n:=n) (K:=K) (o:=2) (d:=d₀)
    hS (by norm_num) hd₀
  have hΛ₁ := effective_proxy_signed_pairs_native_long (n:=n) (K:=K) (o:=1) (d:=d₁)
    hS (by norm_num) hd₁
  constructor
  · have hOuter : (∑ p∈(effectiveProxyTotalLengthPairs K 2).filter
        (fun p=>p.1+p.2+2∈S),F p.1 p.2) =
        ∑ p∈effectiveProxyTotalLengthPairs K 2\(range d₀ ×ˢ range d₀),
          effectiveProxySignedPhysicalSpokePair m r t s x y p.1 p.2 := by
      rw [←hΛ₀, sdiff_eq_filter]
      exact (Finset.sum_filter ..).symm
    rw [←hOuter,←H.1]
    refine sum_congr rfl fun L _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun j _=>?_
    have hJ := effective_proxy_signed_interior_selector j d₀ d₂
    by_cases h : (j.val,j.rev.val)∉range d₀ ×ˢ range d₀
    · have hSel := fun h' => h (hJ.mp h')
      simp only [ite_eq_left hSel,F,ite_eq_left h]
      exact effective_proxy_signed_spoke_endpoint_pair_reindex m r t s x y j
    · have hSel := not_not_intro (hJ.mpr (not_not.mp h))
      simp only [ite_eq_right hSel,F,ite_eq_right h,sum_const_zero]
  · have hOuter : (∑ p∈(effectiveProxyTotalLengthPairs K 1).filter
        (fun p=>p.1+p.2+1∈S),G p.1 p.2) =
        ∑ p∈effectiveProxyTotalLengthPairs K 1\(range d₁ ×ˢ range d₁),
          effectiveProxySignedPhysicalFacePair m r t s x y p.1 p.2 := by
      rw [←hΛ₁, sdiff_eq_filter]
      exact (Finset.sum_filter ..).symm
    rw [←hOuter,←H.2]
    refine sum_congr rfl fun L _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun j _=>?_
    have hJ := effective_proxy_signed_face_selector j d₁
    by_cases h : (j.val,j.rev.val)∉range d₁ ×ˢ range d₁
    · have hSel := fun h' => h (hJ.mp h')
      simp only [ite_eq_left hSel,G,ite_eq_left h]
      exact effective_proxy_signed_face_endpoint_pair_reindex m r t s x y j
    · have hSel := not_not_intro (hJ.mpr (not_not.mp h))
      simp only [ite_eq_right hSel,G,ite_eq_right h,sum_const_zero]

#print axioms effective_proxy_signed_long_pair_reindex
end
end JSP960.TrueFourCycle
