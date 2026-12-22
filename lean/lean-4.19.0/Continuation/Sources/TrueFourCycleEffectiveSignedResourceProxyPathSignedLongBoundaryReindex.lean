module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSelectors
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedBoundaryFiniteEntry
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveProxySignedBoundaryLengths (S : Finset ℕ) (d : ℕ) : Finset ℕ :=
  ((S.filter fun L=>d≤L-1).image fun L=>L-1)

/-- Exact boundary one-arm natural order after removing the same
head as the actual positive boundary solver. -/
theorem effective_proxy_signed_boundary_length_shift
    (S : Finset ℕ) (d : ℕ) (hS : ∀ L∈S,0<L) (F : ℕ→ℝ) :
    (∑ L∈S,if ¬L-1<d then F (L-1) else 0) =
      ∑ p∈effectiveProxySignedBoundaryLengths S d,F p := by
  classical
  have hEq : (∑ L∈S,if ¬L-1<d then F (L-1) else 0) =
      ∑ L∈S.filter (fun L=>d≤L-1),F (L-1) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro L _
    simp only [not_lt]
  rw [hEq]
  unfold effectiveProxySignedBoundaryLengths
  symm
  apply sum_image
  intro L hL K hK hEq
  have hL' := hS L (mem_filter.mp hL).1
  have hK' := hS K (mem_filter.mp hK).1
  change L-1=K-1 at hEq
  omega

theorem effective_proxy_signed_boundary_long_index_bound
    (S : Finset ℕ) (d : ℕ) :
    ∀ p∈effectiveProxySignedBoundaryLengths S d,d≤p := by
  intro p hp
  obtain ⟨L,hL,rfl⟩:=mem_image.mp hp
  exact (mem_filter.mp hL).2

/-- Recover the two exact endpoint programs, reindexing L to the
ordered moving-arm length p=L−1. Each endpoint orientation uses
the same selected horizons; their signs stay at p+1. -/
theorem effective_proxy_signed_long_boundary_reindex
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (t s : ℝ) (x y : I)
    (S : Finset ℕ) (d d₀ : ℕ) (hS : ∀ L∈S,0<L) :
    let P (L : ℕ) := {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y}
    let μ (L : ℕ) := fun _ : Fin L=>clockMeasure
    let A (L : ℕ) (w : P L) := effectiveProxySignedSpokePiece (μ L)
      (effectiveLabelPathLifetimes w.val m r) t s
    let J := effectiveProxySignedBoundaryLengths S d
    ((∑ L∈S,∑ w : P L,if ¬effectiveProxySpokeIndexHead L d₀ d (Fin.last L)
        then A L w (Fin.last L) else 0)=(∑ p∈J,∑ w : P (p+1),A (p+1) w (Fin.last (p+1)))) ∧
    ((∑ L∈S,∑ w : P L,if ¬effectiveProxySpokeIndexHead L d₀ d 0 then A L w 0 else 0)=
      (∑ p∈J,∑ w : P (p+1),A (p+1) w 0)) := by
  classical
  intro P μ A J
  constructor
  · refine Eq.trans ?_ (effective_proxy_signed_boundary_length_shift S d hS
      (fun p=>∑ w : P (p+1),A (p+1) w (Fin.last (p+1))))
    apply sum_congr rfl
    intro L hL
    unfold effectiveProxySpokeIndexHead
    simp only [Fin.val_last,or_true,ite_true]
    have hLen : L-1+1=L := by have := hS L hL;omega
    rw [hLen]
    split <;> simp
  · refine Eq.trans ?_ (effective_proxy_signed_boundary_length_shift S d hS
      (fun p=>∑ w : P (p+1),A (p+1) w 0))
    apply sum_congr rfl
    intro L hL
    unfold effectiveProxySpokeIndexHead
    simp only [Fin.val_zero,true_or,ite_true]
    have hLen : L-1+1=L := by have := hS L hL;omega
    rw [hLen]
    split <;> simp

#print axioms effective_proxy_signed_boundary_length_shift
#print axioms effective_proxy_signed_boundary_long_index_bound
#print axioms effective_proxy_signed_long_boundary_reindex
end
end JSP960.TrueFourCycle
