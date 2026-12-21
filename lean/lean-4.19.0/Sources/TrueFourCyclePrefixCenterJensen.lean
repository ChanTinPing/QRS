module

public import TerminalEdgeMassNativeSuffixOriginalCount
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section

theorem finite_mean_abs_center {W : Type*} (P : OutcomeLaw W) (f : W→ℝ) (c : ℝ) :
    |mean P f-c|≤mean P (fun w=>|f w-c|) := by
  unfold mean
  have H : (∑ w∈P.outcomes,P.weight w*f w)-c = ∑ w∈P.outcomes,P.weight w*(f w-c) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,P.total,one_mul]
  rw [H]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl (fun w hw=>by rw [abs_mul,abs_of_nonneg (P.weight_nonneg w hw)])

theorem accepted_prefix_conditional_mean_tail (T : Finset Offer) (s : ℕ)
    (g : Graph) (hg : g.Nodup) (f : Graph→ℝ) (c L : ℝ) (hL : 0<L)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    prob (prefixLaw T s g) (fun w=>decide (L≤|mean (suffixLaw T (host g w))
        (fun r=>f (suffixTerminal T (host g w) r))-c|)) ≤
      mean (rankOutcomeLaw e) (fun r=>|f (terminalGraph g Subtype.val r)-c|)/L := by
  let P := prefixLaw T s g
  let f' := fun w : PrefixTrace s => |mean (suffixLaw T (host g w))
        (fun r=>f (suffixTerminal T (host g w) r))-c|
  have hJ (w : PrefixTrace s) : f' w≤mean (suffixLaw T (host g w))
      (fun r=>|f (suffixTerminal T (host g w) r)-c|) :=
    finite_mean_abs_center _ _ _
  have hT := mixed_terminal_mean_eq_one_rank T s g hg (fun G=>|f G-c|) e
  rw [mixedLaw,compound_mean (prefixLaw T s g) (fun w=>suffixLaw T (host g w))
    (fun w r=>|f (suffixTerminal T (host g w) r)-c|)] at hT
  apply (le_div_iff₀ hL).mpr
  calc
    _ ≤ mean P f' := by
      change (∑ w∈P.outcomes,P.weight w*bit (decide (L≤f' w)))*L≤_
      rw [Finset.sum_mul]
      unfold mean
      apply sum_le_sum
      intro w hw
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg w hw)
      by_cases h : L≤f' w
      · simp [bit,h]
      · simp [bit,h,f']
    _ ≤ mean (rankOutcomeLaw e) (fun r=>|f (terminalGraph g Subtype.val r)-c|) := by
      rw [←hT]
      unfold mean
      apply sum_le_sum
      intro w hw
      exact mul_le_mul_of_nonneg_left (hJ w) (P.weight_nonneg w hw)

#print axioms accepted_prefix_conditional_mean_tail
end
end JSP960.TrueFourCycle
