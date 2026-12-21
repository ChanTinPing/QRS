module

public import BookJointSurvivalLowerCertificatePhysical
public import BookJointSurvivalPhysicalUpperOnly
public import BookSingleSurvivalAggregateAsymptotic
@[expose] public section

/-! Assemble the aggregate true first moment. This removes the
unnecessary premise of a relatively accurate probability for every
individual genuine book. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap
open JSP960.BookSingleSurvival ActualNormalizedFirst ActualCutRates IntegerCut PrefixMixture
open JSP960.BookSingleSurvival.GatedMoment JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.Catalog Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem mixed_first_eq_original_rank_first (T : Finset Offer) (steps : ℕ) (G : Graph)
    (hG : G.Nodup) (good : ℕ → Graph → Prop) (U : Finset ℕ) (k : ℕ) :
    first (mixedLaw T steps G) (allSecondBooks U k) (mixedGatedHit T steps 0 G good) =
    first (actualRankLaw T) (allSecondBooks U k)
      (graphBookHit (actualRankGate T steps G good) (actualRankTerminal T G)) := by
  rw [first_eq_query_sum,first_eq_query_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact mixed_joint_probability_eq_one_rank T steps G hG
    (fun w H => decide (traceGood good 0 G w) && bookPresent (fun x y => edge x y ∈ H) b)
    (Fintype.equivFin (OfferType T.toList)).symm

theorem canonical_seed_empty_guarded_eq_pass (T : Finset Offer) (steps : ℕ) (G : Graph)
    (hG : G.Nodup) (good : ℕ → Graph → Prop) :
    guardedSeedSurvival T ∅ good steps 0 G =
    prob (actualRankLaw T) (actualRankGate T steps G good) := by
  rw [guardedSeedSurvival_eq_prefixValue,actual_rank_gate_prob_eq_guarded_unit T steps G hG]
  simp only [Finset.empty_subset,decide_true,bit,ite_true,prefixValue]

set_option maxHeartbeats 1550000 in
theorem actual_aggregate_first_from_enhanced_pool {c u b : ℝ}
    (hc : 0 < c) (hu : 0 < u) (huThin : u ≤ sharedCutEta) (hb : 0 < b) (hbU : b ≤ u/8)
    (δ poolErr : ℕ → ℝ)
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (hPErr : ∀ᶠ n : ℕ in atTop, 0 ≤ poolErr n ∧ poolErr n ≤ (n:ℝ)^(-b))
    (base good : ℕ → ℕ → Graph → Prop)
    (hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (physicalCompleteOffers n)
      (physicalCompleteGraph n) (base n))
    (hImpl : ∀ n i G, good n i G → sharedEnhancedGuard n (base n) i G)
    (hPool : ∀ᶠ n : ℕ in atTop, ∀ G, good n (lowerCommonSteps n) G →
      ∀ x ∈ Finset.range n, ∀ y ∈ Finset.range n, x ≠ y →
        (1-poolErr n)*lowerCommonD n ≤ ((allPairWedges (physicalCompleteOffers n) G (edge x y)).card:ℝ) ∧
        ((allPairWedges (physicalCompleteOffers n) G (edge x y)).card:ℝ) ≤ (1+poolErr n)*lowerCommonD n)
    (hFail : Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n))
      (fun r => !actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n) (good n) r))
      atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (1-err n)*mass n (tipCount c n) (nominalTerminalEdge n) ≤
        first (actualRankLaw (physicalCompleteOffers n)) (allSecondBooks (Finset.range n) (tipCount c n))
          (graphBookHit (actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
            (good n)) (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n))) := by
  let T := physicalCompleteOffers
  let g := physicalCompleteGraph
  let k := tipCount c
  let d := witnessDepth
  let D := lowerCommonD
  let H := lowerCommonSteps
  let M := lowerCommonM₀
  let B := sharedLowerRows
  let eps := sharedLowerCavityError u
  let bad (n : ℕ) := prob (actualRankLaw (T n)) (fun r => !actualRankGate (T n) (H n) (g n) (good n) r)
  let W (n : ℕ) := lowWitnessBudget (6*d n+5) (H n) (k n) (M n) (D n) (δ n) (poolErr n) (D n)
  let E (n : ℕ) := actualLowerError (k n) (D n) (poolErr n) (eps n) (bad n) (W n)
  have hMar := eventually_shared_lower_certificate_margins hu huThin δ hδ
  have hPure := shared_cut_pure_tracker_margins hc hu huThin δ hδ
  have hLoc := eventually_physical_lower_input_from_enhanced hc hu huThin δ hδ base hBase
  have hBound := eventual_const_rpow_absorption (c:=3) (a:=(-u/4)) (b:=(-b)) (by linarith)
  have hNum : ∀ᶠ n : ℕ in atTop, (n:ℝ)^b ≤ D n ∧
      0 ≤ δ n ∧ δ n ≤ ((n:ℝ)^b)⁻¹ ∧
      0 ≤ poolErr n ∧ poolErr n ≤ ((n:ℝ)^b)⁻¹ ∧
      0 ≤ eps n ∧ eps n ≤ ((n:ℝ)^b)⁻¹ := by
    filter_upwards [hδ,hPErr,hPure,hBound,eventually_ge_atTop (1:ℕ)] with n hδn hp hD he hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rw [←Real.rpow_neg hn0]
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans hD.hdlo,hδn.1,
      hδn.2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)),hp.1,hp.2,
      by unfold eps sharedLowerCavityError sharedLowerRadius; positivity,he⟩
  obtain ⟨_,hErr,hSpread,hLong⟩ := cut_numeric_errors_vanish hc sharedCutEta_lower_admissible.1
    sharedCutEta_lower_admissible.2 hb (by linarith) D δ poolErr eps bad
      (hNum.mono fun _ h => h.1) (hNum.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)
      (hNum.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩) (hNum.mono fun _ h => h.2.2.2.2.2) hFail
  have hK := (tipCount_mul_log_div_log hc).eventually (Ioi_mem_nhds hc)
  refine ⟨E,hErr,?_⟩
  filter_upwards [hMar,hBase,hLoc,hPool,hNum,hPure,hK,
    hErr.eventually_lt_const (show (0:ℝ)<1 by norm_num),
    hSpread.eventually_lt_const (show (0:ℝ)<1 by norm_num),hLong 2,
    nominal_terminal_calibration,eventually_ge_atTop (12:ℕ)] with
    n hM hB hC hPoolN hNumN hPN hKN hErrN hSpreadN hLongN hP hn
  have hk : 2 ≤ k n := by
    by_contra! h
    have hu : k n = 0 ∨ k n = 1 := by omega
    change 0 < ((k n:ℝ)*Real.log (k n:ℝ)/Real.log (n:ℝ)) at hKN
    rcases hu with h0 | h1
    · simp [h0] at hKN
    · simp [h1] at hKN
  have hBad : 0 ≤ bad n := by
    unfold bad prob
    exact Finset.sum_nonneg fun r hr => mul_nonneg ((actualRankLaw (T n)).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num)
  have hGate : 1-bad n ≤ guardedSeedSurvival (T n) ∅ (good n) (H n) 0 (g n) := by
    rw [canonical_seed_empty_guarded_eq_pass _ _ _ hB.startNodup]
    have hh := actual_gate_probability_complement (actualRankLaw (T n)) (actualRankGate (T n) (H n) (g n) (good n))
    change prob (actualRankLaw (T n)) (actualRankGate (T n) (H n) (g n) (good n)) + bad n = 1 at hh
    linarith
  have hGood (i : ℕ) (G : Graph) (h : good n i G) : G.Nodup ∧
      (G.toFinset.card:ℝ)=M n-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y : ℝ, D n ≤ Y ∧ ∀ e ∈ G,
         (1-δ n)*Y ≤ ((trackingWedges (T n) G e).card:ℝ) ∧
         ((trackingWedges (T n) G e).card:ℝ) ≤ (1+δ n)*Y := by
    obtain ⟨hi,hNd,hMass,hEn,_,hRows⟩ := hB.point i G (hImpl n i G h).1
    have hm0 : 0 < M n := by linarith [hPN.hMass,Nat.cast_nonneg (α:=ℝ) (H n)]
    have hi' : (i:ℝ) ≤ H n := by exact_mod_cast hi
    have h₀ : 0 ≤ (M n-3*(H n:ℝ))/M n := div_nonneg hPN.hMass.le hm0.le
    have h₁ : (M n-3*(H n:ℝ))/M n ≤ (M n-3*(i:ℝ))/M n :=
      div_le_div_of_nonneg_right (by linarith) hm0.le
    exact ⟨hNd,hMass,hEn,_,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) (Nat.cast_nonneg _),hRows⟩
  have hpCal : (nominalTerminalEdge n)^2 = 1/(2*(n:ℝ)) := by
    rw [hP.2.1]; ring
  rw [←mixed_first_eq_original_rank_first _ _ _ hB.startNodup]
  apply actual_normalized_first_from_guard (T n) (Finset.range n) (g n) (good n) (k n) (d n) n (B n) 2 (H n)
    hk (Finset.card_range n) (by omega) (fun _ => mem_physicalCompleteOffers)
    (M n) (D n) (δ n) (poolErr n) (D n) (eps n) (bad n) (nominalTerminalEdge n)
    hM.hD hM.hD hPN.hMass hNumN.2.1 hNumN.2.2.2.1 hNumN.2.2.2.2.2.1 hBad hP.1.le hpCal rfl
    (by simpa only [Nat.cast_ofNat] using hM.hB) hLongN hSpreadN.le hGate hGood hPoolN ?_ hErrN.le
  intro A hA x y hxy hAe G hG
  dsimp only
  intro C hC' hBook
  have he : Fintype.card {j // j ∈ C} = k n :=
    (Fintype.card_coe C).trans (Finset.mem_powersetCard.mp hC').2
  rw [←he]
  exact hC G (hImpl n _ G hG) _ x y _ hBook

end
end JSP960.BookJointSurvival.Timeline
