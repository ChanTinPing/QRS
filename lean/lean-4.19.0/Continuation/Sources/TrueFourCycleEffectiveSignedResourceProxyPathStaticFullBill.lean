module

public import TrueFourCycleEffectiveSignedResourceProxyPathStaticWordPin
public import TrueFourCycleEffectiveDuplicateOccupiedFlat
public import TrueFourCycleEffectiveOrderedWalkMatrix
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The bare full occupied word sum is exactly a single masked
matrix power. The check on final label is not a fresh independent
edge, nor an unconditioned endpoint sum. -/
theorem effective_proxy_static_full_word_exact
    (A M : Matrix I I ℝ) (L : ℕ) :
    (∑ x : I,∑ y : Fin L→I,M x ((Fin.cons (α := fun _ : Fin (L+1) => I) x y) (Fin.last L))*
      effectiveProxyStaticWordWeight A x y)=
       ∑ x : I,∑ z : I,M x z*(A^L) x z := by
  classical
  apply sum_congr rfl
  intro x _
  have hh (z : I) : (A^L) x z = ∑ y : Fin L→I,
      if (Fin.cons (α := fun _ : Fin (L+1) => I) x y) (Fin.last L)=z then effectiveProxyStaticWordWeight A x y else 0 := by
    rw [←List.prod_replicate]
    exact (effective_ordered_walk_entry_eq_product (List.replicate L A) x z).symm.trans
      (effective_proxy_static_word_entry A L x z)
  simp_rw [hh,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single ((Fin.cons (α := fun _ : Fin (L+1) => I) x y) (Fin.last L))]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

/-- One physical bare-word block of length K flat at the
1/|link| scale pays the occupied-closure budget for every longer
word. Only the excess length incurs the positive column cap. -/
theorem effective_proxy_static_full_word_bill
    (A M : Matrix I I ℝ) (K L : ℕ) (hKL : K≤L) {P d : ℝ}
    (hP : 0≤P) (hd : 0≤d) (hM : ∀ i j,0≤M i j)
    (hA : ∀ j,columnAbs A j≤P) (hFlat : ∀ i j,|(A^K) i j|≤d) :
    (∑ x : I,∑ y : Fin L→I,M x ((Fin.cons (α := fun _ : Fin (L+1) => I) x y) (Fin.last L))*
      effectiveProxyStaticWordWeight A x y) ≤
        (∑ x : I,∑ z : I,M x z)*(d*P^(L-K)) := by
  rw [effective_proxy_static_full_word_exact]
  have H (x z : I) : |(A^L) x z|≤d*P^(L-K) := by
    have H := effective_list_word_long_flat (fun _ : ℝ=>A) K hP hd (fun _=>hA)
      (by
        intro ts ht i j
        simpa [List.map_const',List.prod_replicate,ht] using hFlat i j)
      (List.replicate L 0) (by simpa using hKL) x z
    simpa [List.map_const',List.prod_replicate] using H
  simp_rw [sum_mul]
  exact sum_le_sum fun x _=>sum_le_sum fun z _=>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (H x z)) (hM x z)

#print axioms effective_proxy_static_full_word_bill
end
end JSP960.TrueFourCycle
