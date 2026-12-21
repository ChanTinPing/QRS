module

public import TrueFourCycleSameMOrdinaryNominalSignedPath
public import TrueFourCycleThinJointGuardLoss
public import TrueFourCycleIndependentOffShortFullPrefixProjection
public import TrueFourCycleIndependentOffSplitForecastTail
@[expose] public section

/-! Source only. The signed-path alternative can read a thin
absolute tail on the native original accepted prefix law. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.JointRankLaw (acceptedTrace)
open JSP960.BookSingleSurvival.RankPermutation (rankList)
open scoped Classical BigOperators Topology
noncomputable section

theorem ordinary_trace_host_eq_off_trace_host (k i : ℕ) (G : Graph) (w : PrefixTrace k) :
    ordinaryTraceHostAt i G w=offTraceHostAt k i G w := by
  induction k generalizing i G with
  | zero => cases i <;> rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (advance G w.1) w.2

def ordinaryNativeThinSignedPrefixSum (n : ℕ) (base : Offer)
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  ∑ i∈ordinaryThinBand n,ordinaryNativeSignedLinearDrift n base (ordinaryNominalCenter n) i
    (offTraceHostAt (lowerCommonSteps n) i (physicalCompleteGraph n) w)

theorem ordinary_native_thin_signed_sum_eq_rank_score (n : ℕ) (base : Offer)
    (w : PrefixTrace (lowerCommonSteps n)) :
    (∑ i∈range (lowerCommonSteps n),if ordinaryQuarterJoin n≤ i then
        ordinaryNativeSignedLinearDrift n base (ordinaryNominalCenter n) i
          (ordinaryTraceHostAt i (physicalCompleteGraph n) w) else 0)=
      ordinaryNativeThinSignedPrefixSum n base w := by
  simp_rw [ordinary_trace_host_eq_off_trace_host (lowerCommonSteps n)]
  rw [←Finset.sum_filter]
  unfold ordinaryNativeThinSignedPrefixSum
  apply Finset.sum_congr _ (fun _ _=>rfl)
  ext i
  simp only [mem_filter,mem_range,ordinaryThinBand,mem_Ico,and_comm]

theorem ordinary_actual_thin_signed_path_tail_of_joint_prefix (r : ℕ) (a : ℝ) (base : Offer)
    (δ : ℝ)
    (hThin : Tendsto (fun n : ℕ=>prob (independentOffPrefixLaw n) (fun w=>decide
      (traceGood (offLongRootJointGuard r n) 0 (physicalCompleteGraph n) w ∧
        δ*(n:ℝ)^(3/2:ℝ)< |ordinaryNativeThinSignedPrefixSum n base w|))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativeSignedWindowPathBad n r (ordinaryQuarterJoin n) (lowerCommonSteps n)
        a base (ordinaryNominalCenter n) (δ*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) := by
  let F (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := decide
    (traceGood (offLongRootJointGuard r n) 0 (physicalCompleteGraph n) w ∧
      δ*(n:ℝ)^(3/2:ℝ)< |ordinaryNativeThinSignedPrefixSum n base w|)
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hLoss := ((tendsto_rpow_neg_atTop (show (0:ℝ)<10 by norm_num)).comp hCast).const_mul (15:ℝ)
  have hLim := hLoss.add hThin
  simp only [mul_zero,add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · unfold prob
    exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
      (by unfold bit; split <;> norm_num)
  · filter_upwards [off_thin_joint_guard_rank_loss 10 (by norm_num)] with n hLoss
    let T := physicalCompleteOffers n
    let G := physicalCompleteGraph n
    let H := lowerCommonSteps n
    let w (z : ActualRank T) := acceptedTrace H (scan G (rankList z)).2
    let loss := ordinarySharpLossOn n r H a (offLongRootJointGuard r n)
    have hRank : prob (actualRankLaw T) (fun z=>F n (w z))=prob (independentOffPrefixLaw n) (F n) :=
      rank_accepted_prefix_probability T H G (completeInitial_nodup n) (F n)
    rw [←hRank]
    refine (ordinary_finite_prob_union_of_imp _ _ loss (fun z=>F n (w z)) ?_).trans ?_
    · intro z hz
      have h : traceGood (degreeGateStrongPrefix n r a) 0 G (w z) ∧
        δ*(n:ℝ)^(3/2:ℝ)< |∑ i∈range H,if ordinaryQuarterJoin n≤ i then
          ordinaryNativeSignedLinearDrift n base (ordinaryNominalCenter n) i
            (ordinaryTraceHostAt i G (w z)) else 0| := of_decide_eq_true hz
      have hLarge : δ*(n:ℝ)^(3/2:ℝ)< |ordinaryNativeThinSignedPrefixSum n base (w z)| := by
        rw [←ordinary_native_thin_signed_sum_eq_rank_score n base (w z)]
        exact h.2
      by_cases ht : traceGood (offLongRootJointGuard r n) 0 G (w z)
      · exact Or.inr (decide_eq_true ⟨ht,hLarge⟩)
      · apply Or.inl
        change (decide (traceGood (degreeGateStrongPrefix n r a) 0 G (w z)) &&
          !decide (traceGood (offLongRootJointGuard r n) 0 G (w z)))=true
        simp [h.1,ht]
    · exact add_le_add_right (hLoss H (le_refl H) r a) _

#print axioms ordinary_actual_thin_signed_path_tail_of_joint_prefix
end
end JSP960.TrueFourCycle
