module

public import TrueFourCycleEffectiveSignedPrefixSpokeTop
public import TrueFourCycleEffectiveDuplicateWalkExpansion
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_duplicate_word_dominated (A B : ℝ→Matrix I I ℝ) {δ : ℝ}
    (hδ : 0≤δ) (hA : ∀ t i j,|A t i j|≤δ) (hB : ∀ t i j,0≤B t i j)
    (k : ℕ) (x y : Fin k→ℝ) (i j : I) :
    |effectiveDuplicatePathProduct A B k x y i j|≤
      δ^k * effectivePhaseWordProduct (fun t=>(B t)ᵀ) k y i j := by
  induction k generalizing i j with
  | zero => simp [effectiveDuplicatePathProduct,effectivePhaseWordProduct,Matrix.one_apply,abs_ite]
  | succ k ih =>
    rw [effectiveDuplicatePathProduct,effectivePhaseWordProduct,Matrix.mul_apply,Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul,effectiveDuplicateKernel,abs_mul,abs_of_nonneg (hB _ l i)]
    calc
      _ ≤ (δ*B (y 0) l i)*(δ^k *
          effectivePhaseWordProduct (fun t=>(B t)ᵀ) k (fun t=>y t.succ) l j) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hA _ _ _) (hB _ _ _))
          (ih (fun t=>x t.succ) (fun t=>y t.succ) l j)
          (abs_nonneg _) (mul_nonneg hδ (hB _ _ _))
      _ = _ := by rw [Matrix.transpose_apply,pow_succ']; ring

theorem effective_list_word_long_flat (W : ℝ→Matrix I I ℝ) (K : ℕ)
    {P d : ℝ} (hP : 0≤P) (hd : 0≤d)
    (hW : ∀ t j,columnAbs (W t) j≤P)
    (hFlat : ∀ ts : List ℝ,ts.length=K → ∀ i j,|(ts.map W).prod i j|≤d)
    (ts : List ℝ) (hLen : K≤ts.length) (i j : I) :
    |(ts.map W).prod i j|≤d*P^(ts.length-K) := by
  have hSplit : (ts.map W).prod=((ts.take K).map W).prod*((ts.drop K).map W).prod := by
    nth_rw 1 [←List.take_append_drop K ts]
    rw [List.map_append,List.prod_append]
  rw [hSplit]
  apply effective_product_flat_entry_col _ _ hd
  · exact hFlat _ (by simpa [List.length_take] using min_eq_left hLen)
  · have hC : ∀ (us : List ℝ) j,columnAbs (us.map W).prod j≤P^us.length := by
      intro us
      induction us with
      | nil => intro j; simp [columnAbs,Matrix.one_apply,abs_ite]
      | cons t us ih =>
        intro j
        simpa only [List.map_cons,List.prod_cons,List.length_cons,pow_succ',columnAbs] using
          effective_column_budget_matrix_mul _ _ hP (hW t) ih j
    intro j
    simpa only [List.length_drop] using hC (ts.drop K) j

theorem effective_duplicate_long_word_flat
    (A B : ℝ→Matrix I I ℝ) (K k : ℕ) {P δ d : ℝ}
    (hP : 0≤P) (hδ : 0≤δ) (hd : 0≤d)
    (hA : ∀ t i j,|A t i j|≤δ) (hB : ∀ t i j,0≤B t i j)
    (hBr : ∀ t j,rowAbs (B t) j≤P)
    (hFlat : ∀ ts : List ℝ,ts.length=K → ∀ i j,|(ts.map B).prod i j|≤d)
    (hLen : K≤k) (x y : Fin k→ℝ) (i j : I) :
    |effectiveDuplicatePathProduct A B k x y i j|≤δ^k*d*P^(k-K) := by
  have hFlatT (ts : List ℝ) (h : ts.length=K) (i j : I) : |(ts.map (fun t=>(B t)ᵀ)).prod i j|≤d := by
    have hEq : (ts.map (fun t=>(B t)ᵀ)).prod = ((ts.reverse.map B).prod)ᵀ := by
      rw [Matrix.transpose_list_prod,List.map_map,←List.map_reverse]
      simp [Function.comp_def]
    rw [hEq]
    exact hFlat ts.reverse (List.length_reverse.trans h) j i
  have h := effective_duplicate_word_dominated A B hδ hA hB k x y i j
  rw [effective_phase_word_product_list] at h
  have hT := effective_list_word_long_flat (fun t=>(B t)ᵀ) K hP hd (fun t=>hBr t)
    hFlatT (List.ofFn y) (by simpa only [List.length_ofFn] using hLen) i j
  rw [List.length_ofFn] at hT
  refine (h.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hT) (pow_nonneg hδ k))).trans_eq ?_
  ring

#print axioms effective_duplicate_long_word_flat
end
end JSP960.TrueFourCycle

