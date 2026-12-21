module

public import BookJointSurvivalCanonicalRareWheel
@[expose] public section

/-! Both rare guard add-ons may now be imposed without asking the
genuine one-book proof to condition on either of them. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 950000 in
theorem eventually_canonical_wheel_loss_relative {a c : ℝ} (ha : 0 < a)
    (haThin : a ≤ 2*sharedCutEta) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ sharedUpperRoots c n,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun rank =>
        actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
          (canonicalLiveRowGuard n ((n:ℝ)^(-a))) rank &&
        !actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
          (canonicalTrackCriterion n (a/4) ((n:ℝ)^(-a))) rank) ≤
      (n:ℝ)⁻¹*(nominalTerminalEdge n)^r := by
  let R := sharedWheelOrder-3
  let hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (5:ℝ)
  filter_upwards [eventually_canonical_wheel_bad_hit_rare ha haThin,
    hLog,eventually_ge_atTop (R+1),shared_upper_root_envelope hc] with n hBad hL hn hRoot
  let G := canonicalLiveRowGuard n ((n:ℝ)^(-a))
  let W := canonicalWheelGate n a
  let C := canonicalTrackCriterion n (a/4) ((n:ℝ)^(-a))
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  intro r hr
  have hLoss := actual_rank_lost_guard_le_tracking T H g (completeInitial_nodup n) G
    (fun i g => ¬W i g) (fun _ => 0) (fun _ => 0)
  let G' := fun i g => G i g ∧ ¬¬W i g
  have h : prob (actualRankLaw T) (fun rank => actualRankGate T H g G rank &&
      !actualRankGate T H g C rank) ≤
      prob (actualRankLaw T) (fun rank => actualRankGate T H g G rank &&
        !actualRankGate T H g G' rank) := by
    apply prob_mono_on
    intro rank _ hOld
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hOld ⊢
    refine ⟨hOld.1,?_⟩
    cases hG : actualRankGate T H g G' rank
    · rfl
    · have hR : actualRankGate T H g C rank = true := by
        simp only [actualRankGate,decide_eq_true_eq] at hG ⊢
        apply traceGood_pointwise_mono _ _ _ _ _ hG
        intro i H h
        exact (canonical_live_and_wheel_implies_base n a i H ⟨h.1,Classical.byContradiction h.2⟩).2
      simpa only [hR,Bool.true_eq_false] using hOld.2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hR : ((R+1:ℕ):ℝ) ≤ n := by exact_mod_cast hn
  have hSize : ((R:ℝ)+1)*(n:ℝ) ≤ (n:ℝ)^3 := by
    have h2 : ((R:ℝ)+1)*(n:ℝ) ≤ (n:ℝ)^2 := by push_cast at hR; nlinarith only [mul_le_mul_of_nonneg_right hR hn0.le]
    exact h2.trans (pow_le_pow_right₀ hn1 (by norm_num))
  have hrR : (r:ℝ) ≤ 5*Real.log (n:ℝ) := by
    have h := (show (r:ℝ) ≤ sharedUpperRoots c n by exact_mod_cast hr)
    linarith
  have hExp : (n:ℝ)^(-(4*Real.log (n:ℝ))) = Real.exp (-4*(Real.log (n:ℝ))^2) := by
    rw [Real.rpow_def_of_pos hn0]
    congr 1
    ring
  refine h.trans (hLoss.trans (hBad.trans ?_))
  change (n:ℝ)*(R+1:ℕ)*(n:ℝ)^(-(4*Real.log (n:ℝ))) ≤ _
  rw [hExp,Nat.cast_add,Nat.cast_one,mul_comm (n:ℝ) ((R:ℝ)+1)]
  exact slack_loss_relative_at hn0 hL hSize hrR

set_option maxHeartbeats 850000 in
theorem physical_complete_codegree_thresholds_from_live_rows_single_only
    {cLow cHigh a : ℝ} (hcLow : 0 < cLow) (hc2 : cLow < 2) (hcHigh : 2 < cHigh)
    (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta)
    (dL : ℕ → ℝ) (hLowerRate : Tendsto dL atTop (𝓝 0))
    (hRows : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0))
    (hSingle : ∀ᶠ n : ℕ in atTop, ∀ b ∈ allSecondBooks (Finset.range n) (tipCount cLow n),
      (1-dL n)*(nominalTerminalEdge n)^(2*tipCount cLow n) ≤
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
        graphBookHit (actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
          (canonicalLiveRowGuard n ((n:ℝ)^(-a))))
          (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n)) r b)) :
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount cLow n)) atTop (𝓝 1) ∧
    Tendsto (fun n => actualCodegreeProbability (physicalCompleteOffers n) (physicalCompleteGraph n) n
      (tipCount cHigh n)) atTop (𝓝 0) := by
  have hRates : Tendsto (fun n => dL n+(n:ℝ)⁻¹) atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
    simpa only [Function.comp_def,add_zero] using hLowerRate.add hInv
  refine physical_complete_codegree_thresholds_from_live_rows_and_single hcLow hc2 hcHigh ha haThin
    (fun n => dL n+(n:ℝ)⁻¹) hRates hRows ?_
  filter_upwards [hSingle,eventually_canonical_wheel_loss_relative ha haThin hcLow] with n hs hW b hb
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let old := actualRankGate T H g (canonicalLiveRowGuard n ((n:ℝ)^(-a)))
  let new := actualRankGate T H g (canonicalTrackCriterion n (a/4) ((n:ℝ)^(-a)))
  let p := (nominalTerminalEdge n)^(2*tipCount cLow n)
  have hCmp := prob_and_gate_change (actualRankLaw T) old new (fun w => actualTerminalBook T g w b)
  have hOld := hs b hb
  have hW := hW (2*tipCount cLow n) (show 2*tipCount cLow n ≤ sharedUpperRoots cLow n by
    unfold sharedUpperRoots; omega)
  change (1-dL n)*p ≤ prob (actualRankLaw T) (fun w => old w && actualTerminalBook T g w b) at hOld
  change prob (actualRankLaw T) (fun w => old w && !new w) ≤ (n:ℝ)⁻¹*p at hW
  change (1-(dL n+(n:ℝ)⁻¹))*p ≤ prob (actualRankLaw T) (fun w => new w && actualTerminalBook T g w b)
  nlinarith only [hCmp,hOld,hW]

end
end JSP960.BookJointSurvival.Timeline
