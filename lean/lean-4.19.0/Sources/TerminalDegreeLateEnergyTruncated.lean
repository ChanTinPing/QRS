module

public import TerminalDegreeLateEnergyCritical0795
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw Catalog FirstMoment IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

private theorem terminal_late_trace_endpoint (good : ℕ→Graph→Prop) {H i : ℕ} {w : PrefixTrace H} {g : Graph}
    (h : traceGood good i g w) : good (i+H) (host g w) := by
  induction H generalizing i g with
  | zero => simpa [traceGood,host] using h
  | succ H ih =>
    have hh := ih h.2.2
    simpa only [host,show i+1+H=i+(H+1) from by omega] using hh

theorem terminal_late_prefix_predictor_tail {V : Type*} [Fintype V] [Nonempty V]
    (T : Finset Offer) (H : ℕ) (g : Graph) (good : ℕ→Graph→Prop)
    (D Q : Graph→V→ℝ) (B : Graph→ℝ) (t : ℝ) (ht : 0<t)
    (hLate : ∀ G,good H G →
      PrefixMixture.mean (suffixLaw T G) (fun w=>∑ v,(D (suffixTerminal T G w) v-Q G v)^2)≤B G) :
    let P := prefixLaw T H g
    prob (mixedLaw T H g)
      (fun w=>decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w.1) w.2))))≤
      prob P (fun w=>decide (¬traceGood good 0 g w))+
      prob P (fun w=>decide (traceGood good 0 g w ∧ t/4<terminalVectorEnergy (Q (host g w))))+
      (4/t)*prefixValue T good B H 0 g := by
  intro P
  let A (w : PrefixTrace H) := prob (suffixLaw T (host g w))
    (fun u=>decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w) u))))
  let bd (w : PrefixTrace H) := bit (decide (¬traceGood good 0 g w))
  let qe (w : PrefixTrace H) := bit (decide (traceGood good 0 g w ∧ t/4<terminalVectorEnergy (Q (host g w))))
  let bv (w : PrefixTrace H) := if traceGood good 0 g w then B (host g w) else 0
  have hPt (w : PrefixTrace H) : A w≤bd w+qe w+(4/t)*bv w := by
    by_cases hg : traceGood good 0 g w
    · have hG : good H (host g w) := by simpa only [zero_add] using terminal_late_trace_endpoint good hg
      have hB := hLate _ hG
      have hNon : 0≤B (host g w) := le_trans
        (sum_nonneg (fun u hu=>mul_nonneg ((suffixLaw T (host g w)).weight_nonneg u hu) (by positivity))) hB
      by_cases hQ : t/4<terminalVectorEnergy (Q (host g w))
      · have h0 : 0≤4/t*B (host g w) := by positivity
        simpa [A,bd,qe,bv,hg,hQ,bit] using (terminal_late_outcome_prob_le_one
          (suffixLaw T (host g w)) (fun u=>decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w) u))))).trans
          (le_add_of_nonneg_right h0)
      · simp only [bd,qe,bv,hg,hQ,not_true_eq_false,false_and,true_and,if_true,decide_false,bit,if_false,zero_add]
        have hi : A w≤prob (suffixLaw T (host g w))
            (fun u=>decide (t/4<∑ v,(D (suffixTerminal T (host g w) u) v-Q (host g w) v)^2)) := by
          unfold A prob
          apply sum_le_sum
          intro u hu
          apply mul_le_mul_of_nonneg_left _ ((suffixLaw T (host g w)).weight_nonneg u hu)
          have h := terminal_vector_energy_of_predictor (D (suffixTerminal T (host g w) u)) (Q (host g w))
          by_cases hE : t<terminalVectorEnergy (D (suffixTerminal T (host g w) u))
          · have hE' : t/4<∑ v,(D (suffixTerminal T (host g w) u) v-Q (host g w) v)^2 := by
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
        (fun u=>decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w) u))))
  change PrefixMixture.mean (mixedLaw T H g)
    (fun w=>bit (decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w.1) w.2)))))≤_
  rw [mixedLaw,compound_mean (prefixLaw T H g) (fun w=>suffixLaw T (host g w))
    (fun w u=>bit (decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w) u)))))]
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

#print axioms terminal_late_prefix_predictor_tail
end
end JSP960.TerminalDegreeAdaptive
