module

public import TrueFourCycleEffectiveSignedPropagatorDifference
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def effectiveMatrixBothBound (M : Matrix I I ℝ) (b : ℝ) : Prop :=
  (∀ i,rowAbs M i≤b) ∧ (∀ j,columnAbs M j≤b)

theorem effective_matrix_both_mul (A B : Matrix I I ℝ) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : effectiveMatrixBothBound A a) (hB : effectiveMatrixBothBound B b) :
    effectiveMatrixBothBound (A*B) (a*b) :=
  ⟨effective_row_budget_matrix_mul A B hb hA.1 hB.1,
    effective_column_budget_matrix_mul A B ha hA.2 hB.2⟩

theorem effective_matrix_both_add (A B : Matrix I I ℝ) {a b : ℝ}
    (hA : effectiveMatrixBothBound A a) (hB : effectiveMatrixBothBound B b) :
    effectiveMatrixBothBound (A+B) (a+b) := by
  constructor
  · intro i
    unfold rowAbs at ⊢
    calc
      _ ≤ ∑ j,(|A i j|+|B i j|) := Finset.sum_le_sum (fun j _=>abs_add_le _ _)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (hA.1 i) (hB.1 i)
  · intro j
    unfold columnAbs at ⊢
    calc
      _ ≤ ∑ i,(|A i j|+|B i j|) := Finset.sum_le_sum (fun i _=>abs_add_le _ _)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (hA.2 j) (hB.2 j)

theorem effective_matrix_both_transpose (M : Matrix I I ℝ) {b : ℝ}
    (h : effectiveMatrixBothBound M b) : effectiveMatrixBothBound Mᵀ b :=
  ⟨h.2,h.1⟩

/-- Replace two already-signed evolution arms without expanding absolute
values over their chronological words. The central matrix does not change. -/
theorem effective_signed_two_arm_difference (A B C L R : Matrix I I ℝ) {p m d₁ d₂ : ℝ}
    (hp : 0≤p) (hm : 0 ≤ m) (hd₁ : 0≤d₁) (hd₂ : 0≤d₂)
    (hB : effectiveMatrixBothBound B (2*p)) (hL : effectiveMatrixBothBound L p)
    (hC : effectiveMatrixBothBound C m)
    (hLeftDiff : effectiveMatrixBothBound (A-L) d₁)
    (hRightDiff : effectiveMatrixBothBound (B-R) d₂) :
    effectiveMatrixBothBound (A*C*Bᵀ-L*C*Rᵀ) (d₁*m*(2*p)+p*m*d₂) := by
  have hL' := effective_matrix_both_mul (A-L) C hd₁ hm hLeftDiff hC
  have hR' := effective_matrix_both_mul L C hp hm hL hC
  have hB' := effective_matrix_both_transpose B hB
  have hD' := effective_matrix_both_transpose (B-R) hRightDiff
  have hEq : A*C*Bᵀ-L*C*Rᵀ=(A-L)*C*Bᵀ+L*C*(B-R)ᵀ := by
    rw [Matrix.transpose_sub]
    noncomm_ring
  rw [hEq]
  exact effective_matrix_both_add _ _
    (effective_matrix_both_mul _ _ (by positivity) (by positivity) hL' hB')
    (effective_matrix_both_mul _ _ (by positivity) hd₂ hR' hD')

#print axioms effective_signed_two_arm_difference
end
end JSP960.TrueFourCycle
