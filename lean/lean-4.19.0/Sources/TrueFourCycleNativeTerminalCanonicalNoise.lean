module

public import TrueFourCycleNativeTerminalGuardProbability
public import TrueFourCycleNativeTerminalRankNoise
@[expose] public section

/-! Genuine late noise on one original full triangle ranking.
After the actual accepted cutoff the C4 statistic is concentrated
around its genuine conditional mean at the n^(3/2) scale. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeC4OriginalPrefix (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :
    PrefixTrace (lowerCommonSteps n) :=
  acceptedTrace (lowerCommonSteps n) (scan (physicalCompleteGraph n) (rankList r)).2

def nativeC4OriginalLateNoise (n : ℕ) (p : ℝ) (r : ActualRank (physicalCompleteOffers n)) : ℝ :=
  nativeTerminalC4Score n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r) p -
    nativeTerminalC4Mean n (physicalCompleteOffers n)
      (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r)) p

theorem native_c4_wheels_restrict {n i : ℕ} {G : Graph} (h : nativeC4Wheels n i G) :
    wheelGuard n (lowerCommonSteps n) (2^(33+1)-3) (lowerCommonM₀ n)
      ((n:ℝ)^(-nativeC4CutA/4)) i G := by
  change wheelGuard n (lowerCommonSteps n) (sharedWheelOrder-3) (lowerCommonM₀ n)
      ((n:ℝ)^(-nativeC4CutA/4)) i G at h
  exact h.elim Or.inl (fun hU => Or.inr (fun u b hb => hU u b
    (hb.trans (by norm_num [sharedWheelOrder]))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1900000 in
theorem eventually_canonical_native_terminal_rank_noise (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → p≤(n:ℝ)^(-99/200:ℝ) →
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
        decide (ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n p r|))≤
      (n:ℝ)^(-1:ℝ)+(n:ℝ)^(-1/100:ℝ)/ε^2 := by
  let a := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have ha : 0<a := native_c4_cut_a_pos
  have ha' : a≤2*sharedCutEta := native_c4_cut_a_thin
  have hNoise := eventually_native_terminal_rank_noise (show 0<a/4 by positivity)
    ha ha' δ (canonical_row_delta_eventual ha) ε hε
  filter_upwards [hNoise,eventually_native_c4_strong_bad 1 (by norm_num),
    eventually_native_c4_base_data,eventually_canonical_native_C4_handoff,eventually_ge_atTop (12:ℕ)]
    with n hNoise hBad hBase hPhys hn
  intro p hp hp'
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let keep (h : PrefixTrace H) := traceGood (nativeC4Strong n) 0 g h
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hM
  have hTrack := shared_c4_induced_tracker_all_caps (nativeTerminalWidth n) T g (nativeC4Base n) hBase hm
  have hKeep (h : PrefixTrace H) (hK : keep h) :
      traceGood (nativeC4Strong n) 0 g h ∧ NativeTerminalEndpoint n a T (host g h) ∧
        NativeTerminalC4Geometry n (host g h) := by
    have hEnd : nativeC4Strong n H (host g h) := by
      simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hK
    exact ⟨hK,hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)⟩
  have hEdges : g.toFinset.card≤n^2 := by
    change (physicalCompleteEdges n).toList.toFinset.card≤n^2
    rw [Finset.toList_toFinset,physicalCompleteEdges_card]
    exact Nat.choose_le_pow n 2
  have hCanon : Canonical g := fun e he => (completeInitial_mem n e.1 e.2).mp he |>.1
  have hEvent := hNoise T g (nativeC4Strong n) keep p hp hp' hKeep hTrack
    (completeInitial_nodup n) hCanon (completeTriangleRoster_card n) hEdges
  have hC :
      prob (actualRankLaw T) (fun r => decide (ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n p r|)) ≤
      prob (actualRankLaw T) (fun r => !actualRankGate T H g (nativeC4Strong n) r) +
      prob (actualRankLaw T) (fun r => decide
        (keep (nativeC4OriginalPrefix n r) ∧ ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n p r|)) := by
    unfold prob
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg r hr)
    change bit (decide (ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n p r|)) ≤
      bit (!(decide (keep (nativeC4OriginalPrefix n r))))+
      bit (decide (keep (nativeC4OriginalPrefix n r) ∧ ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n p r|))
    by_cases hK : keep (nativeC4OriginalPrefix n r) <;>
      by_cases hE : ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n p r| <;>
      norm_num [hK,hE,bit]
  exact hC.trans (add_le_add hBad hEvent)

theorem canonical_native_C4_late_noise_tendsto {p : ℕ→ℝ}
    (hp : ∀ᶠ n : ℕ in atTop,0≤p n ∧ p n≤(n:ℝ)^(-99/200:ℝ))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      decide (ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n (p n) r|))) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hNat
  have h2 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/100 by norm_num)).comp hNat).div_const (ε^2)
  have h0 := h1.add h2
  rw [zero_div,add_zero] at h0
  apply squeeze_zero' (Eventually.of_forall (fun n => by
    unfold prob
    exact Finset.sum_nonneg (fun r hr => mul_nonneg ((actualRankLaw _).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num)))) _ h0
  filter_upwards [hp,eventually_canonical_native_terminal_rank_noise ε hε] with n hn hB
  simpa only [Function.comp_apply,show -(1/100:ℝ)=-1/100 by ring] using hB (p n) hn.1 hn.2

end
end JSP960.TrueFourCycle

