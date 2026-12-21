module

public import TrueFourCycleHigherOffDensityGuard
public import BookSingleSurvivalJointRankLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.JointRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Finset
open scoped BigOperators Classical
noncomputable section

def higherOffConditionalTerminalBad (T : Finset Offer) (g : Graph) (bad : Graph→Bool) : ℝ :=
  prob (suffixLaw T g) (fun r=>bad (suffixTerminal T g r))

theorem higher_off_conditional_bad_tower (T : Finset Offer) (H : ℕ)
    (g : Graph) (hg : g.Nodup) (bad : Graph→Bool) :
    mean (prefixLaw T H g) (fun h=>higherOffConditionalTerminalBad T (host g h) bad) =
      prob (actualRankLaw T) (fun r=>bad (actualRankTerminal T g r)) := by
  unfold higherOffConditionalTerminalBad
  have ht := mixed_joint_mean_eq_one_rank T H g hg (fun _ G=>bit (bad G))
    (Fintype.equivFin (OfferType T.toList)).symm
  rw [mixedLaw,compound_mean (prefixLaw T H g) (fun w=>suffixLaw T (host g w))
    (fun w r=>bit (bad (suffixTerminal T (host g w) r)))] at ht
  exact ht

theorem higher_off_conditional_bad_markov (T : Finset Offer) (H : ℕ)
    (g : Graph) (hg : g.Nodup) (bad : Graph→Bool) (s : ℝ) (hs : 0<s) :
    prob (prefixLaw T H g)
      (fun h=>decide (s<higherOffConditionalTerminalBad T (host g h) bad)) ≤
      prob (actualRankLaw T) (fun r=>bad (actualRankTerminal T g r))/s := by
  let D := prefixLaw T H g
  let f (h : PrefixTrace H) :=higherOffConditionalTerminalBad T (host g h) bad
  have hn (h) : 0≤f h := by
    unfold f higherOffConditionalTerminalBad prob
    exact Finset.sum_nonneg (fun w hw=>mul_nonneg ((suffixLaw T (host g h)).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  rw [←higher_off_conditional_bad_tower T H g hg bad]
  unfold prob mean
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro h hh
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg h hh)
  change bit (decide (s<f h))≤f h/s
  by_cases ha : s<f h
  · have hh : (1:ℝ) ≤ f h / s := (le_div_iff₀ hs).mpr (by rw [one_mul]; exact ha.le)
    simpa [bit,ha] using hh
  · simpa [bit,ha] using div_nonneg (hn h) hs.le

#print axioms higher_off_conditional_bad_tower
#print axioms higher_off_conditional_bad_markov
end
end JSP960.TrueFourCycle
