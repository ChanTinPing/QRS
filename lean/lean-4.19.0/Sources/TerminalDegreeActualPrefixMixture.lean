module

public import BookSingleSurvivalGlobalRankLaw
public import BookJointSurvivalOriginalDeletionMaximum
public import TerminalDegreeUniformGridAssembly
@[expose] public section

/-!
# A suffix degree estimate transfers through the genuine accepted prefix

The true mixed prefix/suffix law and a single priority ordering are
identical for an arbitrary final graph event. This wrapper charges
the bad prefix only once, on its actual shared law.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.HistoryExpectation JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem degree_actual_prefix_mixture
    (T : Finset Offer) (initial : Graph) (hg : initial.Nodup) (n steps : ℕ)
    (hf : initial.length≤n) (good query : Graph→Bool)
    (badErr localErr : ℝ) (hLocal : 0≤localErr)
    (hBad : prob (prefixLaw T steps initial) (fun w=> !(good (host initial w)))≤badErr)
    (hGood : ∀ w : PrefixTrace steps, good (host initial w)=true→
        prob (suffixLaw T (host initial w)) (fun r=>query (suffixTerminal T (host initial w) r))≤localErr) :
    greedyMean T (fun H=>bit (query H)) n initial≤badErr+localErr := by
  classical
  rw [←actual_rank_terminal_query_eq_uniform_deletion T initial hg query n hf]
  let u := (Fintype.equivFin (OfferType T.toList)).symm
  have hMix := mixed_terminal_probability_eq_one_rank T steps initial hg query u
  change prob (mixedLaw T steps initial)
      (fun x=>query (suffixTerminal T (host initial x.1) x.2))=
    prob (actualRankLaw T) (fun r=>query (actualRankTerminal T initial r)) at hMix
  rw [←hMix]
  change mean (mixedLaw T steps initial)
    (fun x=>bit (query (suffixTerminal T (host initial x.1) x.2)))≤_
  rw [mixedLaw,compound_mean (prefixLaw T steps initial)
    (fun w=>suffixLaw T (host initial w))
    (fun w r=>bit (query (suffixTerminal T (host initial w) r)))]
  let P := prefixLaw T steps initial
  let q := fun w : PrefixTrace steps =>
    prob (suffixLaw T (host initial w)) (fun r=>query (suffixTerminal T (host initial w) r))
  change mean P q≤_
  have hBound (w : PrefixTrace steps) : q w≤bit (!(good (host initial w)))+localErr := by
    cases h : good (host initial w) with
    | true => simpa [h,bit] using hGood w h
    | false =>
      have hb : q w≤1 := by
        let Q := suffixLaw T (host initial w)
        change (∑ j∈Q.outcomes,Q.weight j*bit (query (suffixTerminal T (host initial w) j)))≤1
        calc
          _≤∑ j∈Q.outcomes,Q.weight j*1 := by
            apply sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left (by cases query (suffixTerminal T (host initial w) j) <;> simp [bit])
              (Q.weight_nonneg j hj)
          _=1:=by simp [Q.total]
      simpa [h,bit] using hb.trans (show 1≤1+localErr by linarith)
  calc
    mean P q≤mean P (fun w=>bit (!(good (host initial w)))+localErr) := by
      unfold mean
      exact sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (hBound w) (P.weight_nonneg w hw))
    _=prob P (fun w=> !(good (host initial w)))+localErr := by
      unfold mean prob
      simp [mul_add,sum_add_distrib,←sum_mul,P.total]
    _≤_ := add_le_add_right hBad _

#print axioms degree_actual_prefix_mixture
end
end JSP960.TerminalDegreeAdaptive
