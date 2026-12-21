module

public import TerminalDegreeLateEnergyTruncated
public import BookPrivateCavitySameMStaticPositiveRootTemplateDegreeInput
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw Catalog FirstMoment IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1200000 in
theorem terminal_late_univariate_prefix_predictor_tail
    (T : Finset Offer) (H : ℕ) (g : Graph) (good : ℕ→Graph→Prop)
    (D Q : Graph→ℝ) (B : Graph→ℝ) (t : ℝ) (ht : 0<t)
    (hLate : ∀ G,good H G →
      PrefixMixture.mean (suffixLaw T G) (fun w=>(D (suffixTerminal T G w)-Q G)^2)≤B G) :
    let P := prefixLaw T H g
    prob (mixedLaw T H g)
      (fun w=>decide (t<(D (suffixTerminal T (host g w.1) w.2))^2))≤
      prob P (fun w=>decide (¬traceGood good 0 g w))+
      prob P (fun w=>decide (traceGood good 0 g w ∧ t/4<(Q (host g w))^2))+
      (4/t)*prefixValue T good B H 0 g := by
  intro P
  let A (w : PrefixTrace H) := prob (suffixLaw T (host g w))
    (fun u=>decide (t<(D (suffixTerminal T (host g w) u))^2))
  let bd (w : PrefixTrace H) := bit (decide (¬traceGood good 0 g w))
  let qe (w : PrefixTrace H) := bit (decide (traceGood good 0 g w ∧ t/4<(Q (host g w))^2))
  let bv (w : PrefixTrace H) := if traceGood good 0 g w then B (host g w) else 0
  have hPt (w : PrefixTrace H) : A w≤bd w+qe w+(4/t)*bv w := by
    by_cases hg : traceGood good 0 g w
    · have hG : good H (host g w) := by simpa only [zero_add] using t4_traceGood_extract_endpoint good _ _ _ hg
      have hB := hLate _ hG
      have hNon : 0≤B (host g w) := le_trans
        (sum_nonneg (fun u hu=>mul_nonneg ((suffixLaw T (host g w)).weight_nonneg u hu) (by positivity))) hB
      by_cases hQ : t/4<(Q (host g w))^2
      · have h0 : 0≤4/t*B (host g w) := by positivity
        simpa [A,bd,qe,bv,hg,hQ,bit] using (terminal_late_outcome_prob_le_one
          (suffixLaw T (host g w)) (fun u=>decide (t<(D (suffixTerminal T (host g w) u))^2))).trans
          (le_add_of_nonneg_right h0)
      · simp only [bd,qe,bv,hg,hQ,not_true_eq_false,false_and,true_and,if_true,decide_false,bit,if_false,zero_add]
        have hi : A w≤prob (suffixLaw T (host g w))
            (fun u=>decide (t/4<(D (suffixTerminal T (host g w) u)-Q (host g w))^2)) := by
          unfold A prob
          apply sum_le_sum
          intro u hu
          apply mul_le_mul_of_nonneg_left _ ((suffixLaw T (host g w)).weight_nonneg u hu)
          have h : (D (suffixTerminal T (host g w) u))^2≤
              2*((D (suffixTerminal T (host g w) u)-Q (host g w))^2+(Q (host g w))^2) := by
            nlinarith only [sq_nonneg (D (suffixTerminal T (host g w) u)-2*Q (host g w))]
          by_cases hE : t<(D (suffixTerminal T (host g w) u))^2
          · have hE' : t/4<(D (suffixTerminal T (host g w) u)-Q (host g w))^2 := by
              linarith only [h,hE,le_of_not_gt hQ]
            simp [bit,hE,hE']
          · simp [bit,hE]
            split <;> norm_num
        refine hi.trans ((terminal_late_outcome_markov _ _ (t/4) (by positivity)
          (fun _ _=>by positivity)).trans ?_)
        have hh := div_le_div_of_nonneg_right hB (show 0≤t/4 by positivity)
        convert hh using 1
        field_simp [ht.ne']
        ring
    · simpa [bd,qe,bv,hg,bit,A] using terminal_late_outcome_prob_le_one (suffixLaw T (host g w))
        (fun u=>decide (t<(D (suffixTerminal T (host g w) u))^2))
  change PrefixMixture.mean (mixedLaw T H g)
    (fun w=>bit (decide (t<(D (suffixTerminal T (host g w.1) w.2))^2)))≤_
  rw [mixedLaw,compound_mean (prefixLaw T H g) (fun w=>suffixLaw T (host g w))
    (fun w u=>bit (decide (t<(D (suffixTerminal T (host g w) u))^2)))]
  change PrefixMixture.mean P A≤_
  refine (sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (hPt w) (P.weight_nonneg _ hw)) :
    PrefixMixture.mean P A≤PrefixMixture.mean P (fun w=>bd w+qe w+(4/t)*bv w)).trans_eq ?_
  rw [prefixValue_eq_mixed_expectation]
  change PrefixMixture.mean P (fun w=>bd w+qe w+(4/t)*bv w)=
    PrefixMixture.mean P bd+PrefixMixture.mean P qe+(4/t)*PrefixMixture.mean P bv
  unfold PrefixMixture.mean
  simp only [mul_add,sum_add_distrib]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _=>by ring)


end
end JSP960.TerminalDegreeAdaptive
