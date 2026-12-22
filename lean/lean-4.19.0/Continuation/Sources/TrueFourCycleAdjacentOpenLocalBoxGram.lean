module

-- Source only. Local supported box error pays a fixed endpoint Gram entry.
public import TrueFourCycleAdjacentOpenSafeProxyReorder
public import TrueFourCycleAdjacentOpenLocalBoxSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

/-- Preserve the exact wedge mask, and sum absolute values only after
the common covariance kernel was already signed-grouped at endpoints. -/
theorem adjacent_open_masked_local_box_swap {n : ℕ}
    (G : Graph) (K : AdjacentWedgeKey n→ℝ) (X B : Fin n→Fin n→ℝ) (E : ℝ)
    (h : ∀ w : AdjacentWedgeKey n,(∑ d,|X w.c d*X d w.a-B w.c d*B d w.a|)≤E) :
    |nativeAdjacentSignedContraction G K X-nativeAdjacentSignedContraction G K B|≤
      E*(∑ w,|K w|) := by
  refine (native_open_passive_swap_absolute G K X B).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  let f (d : Fin n) := |X w.c d*X d w.a-B w.c d*B d w.a|
  have hA :
      (∑ d∈openWedgeFourthLabels w.v w.a w.c,if nativeAdjacentOpenMask G w d then f d else 0)≤E := by
    refine (Finset.sum_le_sum (g:=f) (fun d _=>?_)).trans ?_
    · by_cases hM : nativeAdjacentOpenMask G w d
      · rw [ite_eq_left hM]
      · rw [ite_eq_right hM]
        exact abs_nonneg _
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun d _ _=>abs_nonneg _)).trans (h w)
  have hFold :
      (∑ d∈openWedgeFourthLabels w.v w.a w.c,
        if nativeAdjacentOpenMask G w d then |K w*(X w.c d*X d w.a-B w.c d*B d w.a)| else 0) =
      |K w| * (∑ d∈openWedgeFourthLabels w.v w.a w.c,if nativeAdjacentOpenMask G w d then f d else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hM : nativeAdjacentOpenMask G w d <;> simp [hM,abs_mul,f]
  rw [hFold,mul_comm E]
  exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)

#print axioms adjacent_open_local_box_gram_bound
#print axioms adjacent_open_masked_local_box_swap
end
end JSP960.TrueFourCycle
