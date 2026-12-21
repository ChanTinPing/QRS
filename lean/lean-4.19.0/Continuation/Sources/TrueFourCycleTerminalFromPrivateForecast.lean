module

public import TrueFourCycleActualIndependentOffFromPrivate
public import TrueFourCycleTerminalCoefficientFromNativeSectors
public import SameMFiberNativeSpecialization
public import BookJointSurvivalOriginalDeletionMaximum
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.HistoryExpectation JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

def uniformDeletionC4ErrorProbability (ε : ℝ) (n : ℕ) : ℝ :=
  greedyMean (physicalCompleteOffers n)
    (fun G=>bit (decide (ε≤|nativeTerminalEmpiricalC4Ratio n G-8/3|)))
    (n.choose 2) (physicalCompleteGraph n)

theorem uniformDeletion_C4_error_probability_eq_rank (ε : ℝ) (n : ℕ) :
    uniformDeletionC4ErrorProbability ε n =
      prob (t4RankN n) (fun r=>decide (ε≤nativeRankC4Error n r)) := by
  have hLen : (physicalCompleteGraph n).length=n.choose 2 := by
    change (physicalCompleteEdges n).toList.length=n.choose 2
    rw [Finset.length_toList,physicalCompleteEdges_card]
  exact (actual_rank_terminal_query_eq_uniform_deletion (physicalCompleteOffers n)
    (physicalCompleteGraph n) (completeInitial_nodup n)
    (fun G=>decide (ε≤|nativeTerminalEmpiricalC4Ratio n G-8/3|)) (n.choose 2) hLen.le).symm

theorem uniformDeletion_C4_error_tail_of_private_forecast (base : Offer)
    (hPrivate : ∀ η : ℝ,0<η→Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      (η*(n:ℝ)^(3/2:ℝ)≤|nativePrivateIndependentRankScore n ξ base|))) atTop (𝓝 0)) :
    ∀ ε : ℝ,0<ε→Tendsto (uniformDeletionC4ErrorProbability ε) atTop (𝓝 0) := by
  intro ε hε
  have hRank := actual_rank_C4_error_tail_of_native_independent_off
    (native_independent_off_abs_tail_of_private base hPrivate) ε hε
  exact hRank.congr fun n=>(uniformDeletion_C4_error_probability_eq_rank ε n).symm

theorem native_C4_window_of_rank_error_tail
    (hTail : Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      ((1/4:ℝ)≤nativeRankC4Error n ξ))) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (t4RankN n) (nativeRankC4Window n)) atTop (𝓝 1) := by
  have hComp n : (fun ξ=>decide ((1/4:ℝ)≤nativeRankC4Error n ξ))=
      (fun ξ=> !nativeRankC4Window n ξ) := by
    funext ξ
    simp only [nativeRankC4Error,nativeRankC4Window,show ∀ a : ℝ, (1/4≤a) ↔ ¬(a<1/4)
      from fun a=>not_lt.symm,decide_not]
  have h := hTail.const_sub (1:ℝ)
  rw [sub_zero] at h
  refine h.congr fun n=>?_
  rw [hComp]
  linarith only [actual_gate_probability_complement (t4RankN n) (nativeRankC4Window n)]

/-- The same stated private forecast estimate also gives separation
for arbitrary probability weights on feasible nonempty static fibers. -/
theorem actual_static_fiber_mixture_tv_one_of_private_forecast
    {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (hInf : Tendsto (fun n=>Fintype.card (W n)) atTop atTop)
    (w : ∀ n, ↥(nativeStaticFeasibleSizes (W n)) → ℝ)
    (hw : ∀ n m, 0 ≤ w n m) (hW : ∀ n, ∑ m, w n m = 1)
    (base : Offer)
    (hPrivate : ∀ η : ℝ,0<η→Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      (η*(n:ℝ)^(3/2:ℝ)≤|nativePrivateIndependentRankScore n ξ base|))) atTop (𝓝 0)) :
    Tendsto (fun n=>finiteTV (actualPhysicalStaticLaw (W n))
      (nativeStaticMixtureLaw (W n) (w n) (hw n) (hW n))) atTop (𝓝 1) := by
  apply nativeStaticMixture_tv_one_of_nativeSameMTV W w hw hW
  apply actual_static_sameM_TV_one_of_native_rank_C4 hInf
  apply native_C4_window_of_rank_error_tail
  exact actual_rank_C4_error_tail_of_native_independent_off
    (native_independent_off_abs_tail_of_private base hPrivate) (1/4) (by norm_num)

#print axioms uniformDeletion_C4_error_tail_of_private_forecast
#print axioms actual_static_fiber_mixture_tv_one_of_private_forecast
end
end JSP960.TrueFourCycle
