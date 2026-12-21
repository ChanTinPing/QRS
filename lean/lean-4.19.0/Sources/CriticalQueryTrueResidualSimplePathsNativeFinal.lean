module

public import CriticalQueryTrueResidualSimplePathsNativeActualSuffix
public import RemovalTerminalLawEarlyTrackingBFLRoleMaximum
public import BookPrivateCavityBFLStripeTransfer
public import BookJointSurvivalPhysicalAggregateEndpoint
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Filter Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open RemovalProcess TerminalInvariants RemovalTerminalLaw BookJointSurvival BookJointSurvival.Timeline
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival Catalog Visits IntegerCut
open PrefixMixture BookSingleSurvival.JointRankLaw GlobalRankLaw RankPermutation CodegreeMomentAssembly HistoryExpectation FirstMoment
open scoped Classical Topology ENNReal
noncomputable section

def p3PrefixGood (n : ℕ) (a : ℝ) (g : Graph) : Bool :=
  t4ClassicalBit (t4ActualGood n a (lowerCommonSteps n) g ∧
    ¬t4RootedBoundedSizeBad 152 (sharedCutEta/2) n g ∧
    ¬canonicalAllPairBad n (a/64) (lowerCommonSteps n) g)

theorem native_p3_actual_prefix_exception {a : ℝ} (ha : 0<a) (haΓ : a<canonicalBFLGamma)
    (haη : a≤2*sharedCutEta)
    (hRows : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=> !(p3PrefixGood n a (host (physicalCompleteGraph n) w)))) atTop (𝓝 0) := by
  classical
  let η := sharedCutEta
  let T := physicalCompleteOffers
  let g := physicalCompleteGraph
  let H := lowerCommonSteps
  let W (n : ℕ) (r : ActualRank (T n)) := t4DegreePrefixInputBad 152 a (η/2) n r
  let V (n : ℕ) (r : ActualRank (T n)) := !actualRankGate (T n) (H n) (g n) (canonicalAggregateGuard n a) r
  have hW := t4_degree_prefix_input_bad_small ha haΓ 152 1 (η/2) (by norm_num)
    (by linarith [sharedCutEta_lower_admissible.1])
  have hV := canonical_aggregate_failure_vanishes ha haη hRows
  have hInv : Tendsto (fun n : ℕ=>(n:ℝ)^(-(1:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hInv.add hV)
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg (fun r hr => mul_nonneg ((prefixLaw (T n) (H n) (g n)).weight_nonneg r hr)
        (by unfold bit; split <;> norm_num))
  · filter_upwards [hW] with n hW
    let f (r : PrefixTrace (H n)) := !(p3PrefixGood n a (host (g n) r))
    have hRank := rank_accepted_prefix_probability (T n) (H n) (g n) (completeInitial_nodup n) f
    change prob (prefixLaw (T n) (H n) (g n)) f≤_
    rw [←hRank]
    refine (prob_mono_on _ _ (fun r=>W n r || V n r) (fun r _ hr=>?_)).trans ?_
    · by_contra hBad
      have hB : W n r=false ∧ V n r=false := by simpa only [Bool.or_eq_true,not_or, Bool.not_eq_true] using hBad
      have hC : t4ActualGood n a (H n) (t4ActualPrefixHost n r) ∧
          ¬t4RootedBoundedSizeBad 152 (η/2) n (t4ActualPrefixHost n r) := by
        have hh : ¬(¬t4ActualGood n a (H n) (t4ActualPrefixHost n r) ∨
          t4RootedBoundedSizeBad 152 (η/2) n (t4ActualPrefixHost n r)) := by
          intro hh
          have hT := (t4ClassicalBit_iff _).mpr hh
          change W n r=true at hT
          simp [hB.1] at hT
        push_neg at hh
        exact hh
      have hTrace : traceGood (canonicalAggregateGuard n a) 0 (g n)
          (acceptedTrace (H n) (scan (g n) (rankList r)).2) := by
        have hh := hB.2
        change (!actualRankGate (T n) (H n) (g n) (canonicalAggregateGuard n a) r)=false at hh
        simpa [actualRankGate] using hh
      have hG := (t4_traceGood_extract_endpoint _ _ _ _ hTrace).2
      simp only [zero_add] at hG
      change ¬canonicalAllPairBad n (a/64) (H n) (t4ActualPrefixHost n r) at hG
      have hh : p3PrefixGood n a (t4ActualPrefixHost n r)=true :=
        (t4ClassicalBit_iff _).mpr ⟨hC.1,hC.2,hG⟩
      change (!(p3PrefixGood n a (t4ActualPrefixHost n r)))=true at hr
      simp [hh] at hr
    · exact (finite_prob_or_bound _ _ _).trans (add_le_add_right hW _)

theorem native_p3_common_rows :
    Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-canonicalBFLError)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0) := by
  apply actual_live_rows_tendsto_from_sharedBFL (γ:=canonicalBFLGamma)
    (by norm_num [canonicalBFLGamma,canonicalBFLError,canonicalBFLM]) canonicalBFLM
    (by norm_num [canonicalBFLM]) (by norm_num [canonicalBFLM])
  apply sharedBFL_stripe_tendsto_of_eventual_tail (q:=1) (by norm_num)
  apply eventually_sharedBFL_unconditional_from_physical
    (γ':=canonicalBFLGamma') (a:=canonicalBFLError) (η:=canonicalBFLError)
    (ηD:=canonicalBFLError) (ηS:=canonicalBFLError) (ε:=canonicalBFLPin) (bPow:=canonicalBFLTilt)
  all_goals first | exact eventually_bflRole_canonical_physical_drift |
    norm_num [canonicalBFLM,canonicalBFLGamma,canonicalBFLGamma',canonicalBFLError,canonicalBFLPin,canonicalBFLTilt]

theorem p3_greedy_mean_mono (T : Finset Offer) (q r : Graph→ℝ)
    (h : ∀ g,q g≤r g) (n : ℕ) (g : Graph) :
    greedyMean T q n g≤greedyMean T r n g := by
  induction n generalizing g with
  | zero => exact h g
  | succ n ih =>
    simp only [greedyMean]
    split
    · exact div_le_div_of_nonneg_right (sum_le_sum (fun t _=>ih _)) (Nat.cast_nonneg _)
    · exact h g

theorem p3_greedy_mean_nonneg (T : Finset Offer) (q : Graph→ℝ)
    (h : ∀ g,0≤q g) (n : ℕ) (g : Graph) : 0≤greedyMean T q n g := by
  induction n generalizing g with
  | zero => exact h g
  | succ n ih =>
    simp only [greedyMean]
    split
    · exact div_nonneg (sum_nonneg (fun t _=>ih _)) (Nat.cast_nonneg _)
    · exact h g

theorem native_terminal_uniform_simple_three_paths_scaled {τ : ℝ} (hτ : 0<τ) (hτ12 : τ≤1/12) :
    Tendsto (fun n=>greedyMean (physicalCompleteOffers n)
      (fun G=>bit (nativeTerminalP3Bad n ((1-10*τ)*nativeP3Scale n) ((1+10*τ)*nativeP3Scale n) G))
      (physicalCompleteGraph n).length (physicalCompleteGraph n)) atTop (𝓝 0) := by
  let a := canonicalBFLError
  have ha : 0<a := by norm_num [a,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have haη : a≤sharedCutEta := by norm_num [a,canonicalBFLError,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have haΓ : a<canonicalBFLGamma := by norm_num [a,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hPr := native_p3_actual_prefix_exception ha haΓ (by linarith [sharedCutEta_lower_admissible.1]) native_p3_common_rows
  have hS := native_p3_suffix_good_cut ha haη hτ hτ12 1
  have hInv : Tendsto (fun n : ℕ=>(n:ℝ)^(-(1:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hPr.add hInv)
  · exact Eventually.of_forall fun n=>by
      apply p3_greedy_mean_nonneg
      intro G
      unfold bit
      split <;> norm_num
  · filter_upwards [hS] with n hn
    let T := physicalCompleteOffers n
    let ini := physicalCompleteGraph n
    let H := lowerCommonSteps n
    let good := p3PrefixGood n a
    let query := nativeTerminalP3Bad n ((1-10*τ)*nativeP3Scale n) ((1+10*τ)*nativeP3Scale n)
    apply degree_actual_prefix_mixture T ini (completeInitial_nodup n) ini.length H le_rfl good query _ _
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) le_rfl
    intro w hw
    have h := (t4ClassicalBit_iff _).mp hw
    exact hn _ h.1 h.2.1 h.2.2

#print axioms native_terminal_uniform_simple_three_paths_scaled
end
end JSP960.TerminalDegreeAdaptive.ManySpines

