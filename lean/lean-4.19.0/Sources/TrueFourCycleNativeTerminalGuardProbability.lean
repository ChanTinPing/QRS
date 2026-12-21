module

public import TrueFourCycleNativeTerminalGuards
public import BookJointSurvivalPhysicalAggregateEndpoint
@[expose] public section

/-! True canonical prefix failure can be paid at any prescribed
polynomial rate; the original legacy wheel wrapper's n^(-1) loss is
not used here. The induced guard pays only its additional loss. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.AnnealFixed JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity Filter
open scoped BigOperators Topology
noncomputable section

theorem rank_guard_wheel_and_bad_union (T : Finset Offer) (g : Graph) (H : ℕ)
    (P W B : ℕ→Graph→Prop) :
    prob (actualRankLaw T) (fun r => !actualRankGate T H g
      (fun i G => (P i G ∧ W i G) ∧ ¬B i G) r) ≤
    prob (actualRankLaw T) (fun r => !actualRankGate T H g (fun i G => P i G ∧ W i G) r) +
    prob (actualRankLaw T) (fun r => actualRankGate T H g P r &&
      !actualRankGate T H g (fun i G => P i G ∧ ¬B i G) r) := by
  classical
  unfold prob
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg r hr)
  let w := acceptedTrace H (scan g (JSP960.BookSingleSurvival.RankPermutation.rankList r)).2
  have hImp :
      traceGood (fun i G => P i G ∧ W i G) 0 g w →
      traceGood (fun i G => P i G ∧ ¬B i G) 0 g w →
      traceGood (fun i G => (P i G ∧ W i G) ∧ ¬B i G) 0 g w := by
    intro h₁ h₂
    exact (traceGood_pair_guard w).mpr ⟨h₁,(traceGood_pair_guard w).mp h₂ |>.2⟩
  have hOld : traceGood (fun i G => P i G ∧ W i G) 0 g w → traceGood P 0 g w :=
    fun h => ((traceGood_pair_guard w).mp h).1
  change bit (!(decide (traceGood (fun i G => (P i G ∧ W i G) ∧ ¬B i G) 0 g w))) ≤
    bit (!(decide (traceGood (fun i G => P i G ∧ W i G) 0 g w)))+
    bit ((decide (traceGood P 0 g w)) && !(decide (traceGood (fun i G => P i G ∧ ¬B i G) 0 g w)))
  by_cases hW : traceGood (fun i G => P i G ∧ W i G) 0 g w
  · have hP := hOld hW
    by_cases hB : traceGood (fun i G => P i G ∧ ¬B i G) 0 g w
    · simp [hW,hP,hB,hImp hW hB,bit]
    · by_cases h : traceGood (fun i G => (P i G ∧ W i G) ∧ ¬B i G) 0 g w <;>
        simp [hW,hP,hB,h,bit]
  · by_cases h : traceGood (fun i G => (P i G ∧ W i G) ∧ ¬B i G) 0 g w
    · have h₁ := ((traceGood_pair_guard w).mp h).1
      exact (hW h₁).elim
    · simp [h,hW,bit]
      split <;> norm_num

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem eventually_native_c4_base_bad (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
        !actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n) (nativeC4Base n) r)
      ≤(n:ℝ)^(-q) := by
  let R := sharedWheelOrder-3
  have hW := eventually_integerCut_logSquared_wheel_prefix R native_c4_cut_a_pos
    native_c4_cut_a_thin (by norm_num [sharedCutEta])
  have hM : 3≤canonicalBFLM := by norm_num [canonicalBFLM]
  have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
  have hD := eventually_sharedBFL_degree_before_strips canonicalBFLM hM hMcut
    (γ:=canonicalBFLGamma) (γ':=canonicalBFLGamma') (η:=canonicalBFLError)
    (by norm_num [canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM]) (q+1)
  have hS := eventually_native_c4_stripe_fail (q+1) (by linarith)
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (q+3)
  have hAbs := eventual_const_rpow_absorption (c:=3) (a:=(-(q+1))) (b:=(-q)) (by linarith)
  filter_upwards [hW,hS,hD,hLog,hAbs,eventually_native_c4_stripe_live,
    eventually_ge_atTop (max (R+1) 12)] with n hW hS hD hLn hAbs hLive hn
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let s := physicalCompleteTrackingState n
  let N := (n:ℝ)
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := by linarith
  have hPay : N*(R+1:ℕ)*N^(-Real.log N)≤N^(-(q+1)) := by
    have hRN : ((R+1:ℕ):ℝ)≤N := by change ((R+1:ℕ):ℝ)≤(n:ℝ); exact_mod_cast (show R+1≤n by omega)
    have hR := mul_le_mul_of_nonneg_left hRN hN0.le
    have hPow : N^(-Real.log N)≤N^(-(q+3)) := Real.rpow_le_rpow_of_exponent_le hN
      (by change q+3≤Real.log N at hLn; linarith)
    calc
      _ ≤ (N*N)*N^(-(q+3)) := mul_le_mul hR hPow (by positivity) (by positivity)
      _ = _ := by
        rw [←pow_two,←Real.rpow_natCast,←Real.rpow_add hN0]
        congr 1
        push_cast
        ring
  have hState (z : TrackingState) (h : nativeC4Stripe n z.index z.graph) (_hI : z.index<H) :
      z.graph.Nodup ∧ wheelCutMass (n.choose 2:ℝ) z.index=(z.graph.toFinset.card:ℝ) ∧
      (∀ e∈z.graph.toFinset,e.1≠e.2) ∧ (∀ t,Eligible z.graph t → t∈T) ∧
      (∀ e∈z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card:ℝ)-
          wheelCutDensity n (n.choose 2:ℝ) z.index|≤N^(-nativeC4CutA)*wheelCutDensity n (n.choose 2:ℝ) z.index) := by
    obtain ⟨_,hOK,hRows⟩ := hLive z.index z.graph h
    exact ⟨hOK.1,physicalCompleteStateOK_realMass hOK,
      fun e he => (hOK.2.2 e (List.mem_toFinset.mp he)).1.ne,
      fun t ht => physicalCompleteStateOK_pool hOK ht,hRows⟩
  have hWheel := hW T (nativeC4Stripe n) s rfl (N^(-(q+1))) hState hS
  change 1-N^(-(q+1))-N*(R+1:ℕ)*N^(-Real.log N)≤
    guardedQueryMass T ∅ (nativeC4WheelBase n) (fun _ => 1) H 0 g at hWheel
  rw [←actual_rank_gate_prob_eq_guarded_unit T H g (completeInitial_nodup n) (nativeC4WheelBase n)] at hWheel
  have hComp := actual_gate_probability_complement (actualRankLaw T)
    (actualRankGate T H g (nativeC4WheelBase n))
  have hFailW : prob (actualRankLaw T) (fun r => !actualRankGate T H g (nativeC4WheelBase n) r)≤2*N^(-(q+1)) := by
    linarith only [hComp,hWheel,hPay]
  have hLossD := actual_rank_lost_guard_le_tracking T H g (completeInitial_nodup n)
    (nativeC4Stripe n) (nativeC4DegreeBad n) (fun _ => 0) (fun _ => 0)
  have hLossD' := hLossD.trans hD
  have hUnion := rank_guard_wheel_and_bad_union T g H (nativeC4Stripe n) (nativeC4Wheels n) (nativeC4DegreeBad n)
  change prob (actualRankLaw T) (fun r => !actualRankGate T H g (nativeC4Base n) r)≤_
  exact hUnion.trans ((add_le_add hFailW hLossD').trans (by linarith only [hAbs]))

theorem eventually_native_c4_strong_bad (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
        !actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n) (nativeC4Strong n) r)
      ≤(n:ℝ)^(-q) := by
  let a := nativeC4CutA
  have ha : 0<a := native_c4_cut_a_pos
  have hInd := eventually_c4_induced_gate_cost (show 0<a/4 by positivity) (q+1)
    (fun n : ℕ => (n:ℝ)^(-a)) (canonical_row_delta_eventual ha)
    physicalCompleteOffers physicalCompleteGraph nativeC4Base eventually_native_c4_base_data
  have hAbs := eventual_const_rpow_absorption (c:=2) (a:=(-(q+1))) (b:=(-q)) (by linarith)
  filter_upwards [hInd,eventually_native_c4_base_bad (q+1) (by linarith),hAbs] with n hx hb hA
  have h := sharedEnhancedGuard_missing_probability (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n) (nativeC4Base n) (sharedInducedBad n)
  exact h.trans ((add_le_add hb hx).trans (by linarith only [hA]))

end
end JSP960.TrueFourCycle

