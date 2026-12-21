module

public import TrueFourCycleEffectiveSignedResourceProxyPathSpokeLengthChart
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRetainedTotal
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Exact length selection on both interior sectors. The selector depends
on *total physical links*, so no independent cut by the two arm orders
is made before applying the rectangular-head subtraction. -/
theorem effective_proxy_signed_length_selection (K : ℕ)
    (S : Finset ℕ) (hS : S⊆range (K+1)) (F G : ℕ→ℕ→ℝ) :
    ((∑ L∈S,∑ j : Fin (L-1),F j.val j.rev.val) =
      ∑ p∈(effectiveProxyTotalLengthPairs K 2).filter (fun p=>p.1+p.2+2∈S),F p.1 p.2) ∧
    ((∑ L∈S,∑ j : Fin L,G j.val j.rev.val) =
      ∑ p∈(effectiveProxyTotalLengthPairs K 1).filter (fun p=>p.1+p.2+1∈S),G p.1 p.2) := by
  classical
  have hFilter : (range (K+1)).filter (fun L=>L∈S)=S := by
    ext L
    simp only [mem_filter]
    exact ⟨And.right,fun h=>⟨hS h,h⟩⟩
  constructor
  · have H := effective_proxy_spoke_length_reindex (K+1)
      (fun p q=>if p+q+2∈S then F p q else 0)
    have hI : ((range (K+1) ×ˢ range (K+1)).filter (fun p : ℕ×ℕ=>p.1+p.2+2<K+1))=
          effectiveProxyTotalLengthPairs K 2 := by
      ext p
      simp only [effectiveProxyTotalLengthPairs,mem_filter,mem_product,mem_range]
      omega
    rw [hI] at H
    rw [sum_filter,←H]
    have hEq : (∑ L∈S,∑ j : Fin (L-1),F j.val j.rev.val) =
        ∑ L∈range (K+1),if L∈S then (∑ j : Fin (L-1),F j.val j.rev.val) else 0 := by
      rw [←sum_filter,hFilter]
    rw [hEq]
    apply sum_congr rfl
    intro L _
    have h (j : Fin (L-1)) : j.val+j.rev.val+2=L := by
      have hJ := Fin.val_rev j
      have hLt := j.isLt
      omega
    simp_rw [h]
    by_cases hL : L∈S <;> simp [hL]
  · have H := effective_shared_factor_length_reindex (K+1)
      (fun p q=>if p+q+1∈S then G p q else 0)
    have hI : effectiveSharedLengthIndex (K+1)=effectiveProxyTotalLengthPairs K 1 := by
      ext p
      simp only [effectiveSharedLengthIndex,effectiveProxyTotalLengthPairs,mem_filter,mem_product,mem_range]
      omega
    rw [hI] at H
    rw [sum_filter,←H]
    have hEq : (∑ L∈S,∑ j : Fin L,G j.val j.rev.val) =
        ∑ L∈range (K+1),if L∈S then (∑ j : Fin L,G j.val j.rev.val) else 0 := by
      rw [←sum_filter,hFilter]
    rw [hEq]
    apply sum_congr rfl
    intro L _
    have h (j : Fin L) : j.val+j.rev.val+1=L := by
      have hJ := Fin.val_rev j
      have hLt := j.isLt
      omega
    simp_rw [h]
    by_cases hL : L∈S <;> simp [hL]

#print axioms effective_proxy_signed_length_selection
end
end JSP960.TrueFourCycle
