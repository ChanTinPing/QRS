module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankPrivateTerminalWhp
public import TerminalDegreeActualPolynomial
public import BookSingleSurvivalGlobalRankLaw
public import TerminalDegreeLateEnergyOriginalTransfer
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.TerminalDegreeAdaptive JSP960.BookSingleSurvival.Catalog
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyConditionalDegreeFailure (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let A := physicalCompleteOffers n
  let G := host (physicalCompleteGraph n) h
  let z := 8*(n:ℝ)^(-terminalUniformDegreeExponent)
  let d := nativeDegreeScale n
  prob (suffixLaw A G) (fun w=>nativeTerminalDegreeBad n ((1-z)*d) ((1+z)*d)
    (suffixTerminal A G w))

/-- Conditional tail for the terminal degree cap on the same literal
accepted prefix. A Markov step, not an independent suffix sampling
assumption, converts the strict uniform terminal degree theorem. -/
theorem effective_proxy_conditional_degree_failure_rank :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n))
        (fun ξ=>decide ((n:ℝ)^(-2:ℝ)<effectiveProxyConditionalDegreeFailure n
          (t4ActualPrefixTrace n ξ)))≤2*(n:ℝ)^(-2:ℝ) := by
  classical
  filter_upwards [native_terminal_uniform_degree_polynomial 4 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hD hn
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let z := 8*(n:ℝ)^(-terminalUniformDegreeExponent)
  let d := nativeDegreeScale n
  let q := fun g=>nativeTerminalDegreeBad n ((1-z)*d) ((1+z)*d) g
  let f (h : PrefixTrace H) := effectiveProxyConditionalDegreeFailure n h
  let c := (n:ℝ)^(-2:ℝ)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hc : 0<c := Real.rpow_pos_of_pos hn0 _
  have hAvg : mean (prefixLaw T H G) f≤2*(n:ℝ)^(-4:ℝ) := by
    calc
      _ = mean (mixedLaw T H G) (fun w=>bit (q (suffixTerminal T (host G w.1) w.2))) := by
        symm
        exact compound_mean (prefixLaw T H G) (fun w=>suffixLaw T (host G w))
          (fun w y=>bit (q (suffixTerminal T (host G w) y)))
      _ = prob (actualRankLaw T) (fun ξ=>q (actualRankTerminal T G ξ)) :=
        mixed_terminal_mean_eq_one_rank T H G (completeInitial_nodup n) (fun g=>bit (q g))
          (Fintype.equivFin (OfferType T.toList)).symm
      _ ≤ _ := by
        rw [actual_rank_terminal_query_eq_uniform_deletion T G (completeInitial_nodup n)
          q G.length le_rfl]
        exact hD
  have hMark := terminal_late_outcome_markov (prefixLaw T H G) f c hc
    (fun h _=>by
      unfold f effectiveProxyConditionalDegreeFailure prob
      exact sum_nonneg fun w hw=>mul_nonneg ((suffixLaw T (host G h)).weight_nonneg w hw)
        (by unfold bit;split <;> norm_num))
  let F (h : PrefixTrace H) := decide (c<f h)
  refine (rank_accepted_prefix_probability T H G (completeInitial_nodup n) F).trans_le ?_
  exact (hMark.trans (div_le_div_of_nonneg_right hAvg hc.le)).trans_eq (by
    unfold c
    rw [div_eq_mul_inv,←Real.rpow_neg hn0.le,mul_assoc,←Real.rpow_add hn0]
    norm_num)

#print axioms effective_proxy_conditional_degree_failure_rank
end
end JSP960.TrueFourCycle
