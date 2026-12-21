module

public import TrueFourCycleEffectiveDuplicateKernel
public import TrueFourCycleEffectiveSharedSpokePhaseCutoff
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveDuplicatePathProduct (A B : ℝ→Matrix I I ℝ) :
    (k : ℕ)→(Fin k→ℝ)→(Fin k→ℝ)→Matrix I I ℝ
  | 0,_,_ => 1
  | k+1,x,y =>
      effectiveDuplicateKernel (A (x 0)) (B (y 0)) *
        effectiveDuplicatePathProduct A B k (fun i=>x i.succ) (fun i=>y i.succ)

/-- The right array's times can be reversed before input. This
pointwise positive bound does not share any clock between the two
arms, even when their physical label positions overlap. -/
theorem effective_duplicate_path_product_marginals (A B : ℝ→Matrix I I ℝ) {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q)
    (hA : ∀ t i j,|A t i j|≤q)
    (hB1 : ∀ t i,rowAbs (B t) i≤p) (hB2 : ∀ t j,columnAbs (B t) j≤p)
    (k : ℕ) (x y : Fin k→ℝ) :
    (∀ i,rowAbs (effectiveDuplicatePathProduct A B k x y) i≤(q*p)^k) ∧
      (∀ j,columnAbs (effectiveDuplicatePathProduct A B k x y) j≤(q*p)^k) := by
  induction k with
  | zero =>
    constructor <;> intro i <;>
      simp [effectiveDuplicatePathProduct,rowAbs,columnAbs, Matrix.one_apply,abs_ite,
        eq_comm]
  | succ k ih =>
    rw [effectiveDuplicatePathProduct]
    obtain ⟨h1,h2⟩ := ih (fun i=>x i.succ) (fun i=>y i.succ)
    obtain ⟨hD1,hD2⟩ := effective_duplicate_row_col_budget (A (x 0)) (B (y 0)) hq
      (hA _) (hB1 _) (hB2 _)
    constructor
    · intro i
      simpa only [pow_succ',rowAbs] using effective_row_budget_matrix_mul _ _
        (pow_nonneg (mul_nonneg hq hp) k) hD1 h1 i
    · intro j
      simpa only [pow_succ',columnAbs] using effective_column_budget_matrix_mul _ _
        (mul_nonneg hq hp) hD2 h2 j

theorem effective_duplicate_path_product_entry_sum (A B : ℝ→Matrix I I ℝ) {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q)
    (hA : ∀ t i j,|A t i j|≤q)
    (hB1 : ∀ t i,rowAbs (B t) i≤p) (hB2 : ∀ t j,columnAbs (B t) j≤p)
    (k : ℕ) (x y : Fin k→ℝ) :
    effectiveEntryAbsSum (effectiveDuplicatePathProduct A B k x y) ≤
      (Fintype.card I : ℝ)*(q*p)^k := by
  unfold effectiveEntryAbsSum
  have h := (effective_duplicate_path_product_marginals A B hp hq hA hB1 hB2 k x y).1
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)

#print axioms effective_duplicate_path_product_marginals
#print axioms effective_duplicate_path_product_entry_sum
end
end JSP960.TrueFourCycle
