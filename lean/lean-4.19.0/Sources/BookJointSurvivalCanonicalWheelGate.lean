module

public import BookJointSurvivalCanonicalEndpoint
@[expose] public section

/-! Compute the wheel part of the base gate from the genuine live
codegree corridor, using the existing stopped wheel concentration at
the exact same accepted index. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation AnnealFixed RankPermutation Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def canonicalLiveRowGuard (n : ℕ) (δ : ℝ) (i : ℕ) (G : Graph) : Prop :=
  i ≤ lowerCommonSteps n ∧ CompleteAcceptedAt n i G ∧
    ∀ e ∈ G.toFinset,
      |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ) -
        wheelCutDensity n (lowerCommonM₀ n) i| ≤ δ*wheelCutDensity n (lowerCommonM₀ n) i

theorem actual_rank_gate_prob_eq_guarded_unit (T : Finset Offer) (steps : ℕ) (g : Graph)
    (hg : g.Nodup) (good : ℕ → Graph → Prop) :
    prob (actualRankLaw T) (actualRankGate T steps g good) =
      guardedQueryMass T ∅ good (fun _ => 1) steps 0 g := by
  let f : PrefixTrace steps → Bool := fun w => decide (traceGood good 0 g w)
  change prob (actualRankLaw T) (fun r => f (JSP960.BookSingleSurvival.JointRankLaw.acceptedTrace steps
    (scan g (rankList r)).2)) = _
  rw [rank_accepted_prefix_probability T steps g hg f]
  change _ = prefixValue T good (fun _ => 1) steps 0 g
  rw [prefixValue_eq_mixed_expectation]
  unfold prob mean
  exact Finset.sum_congr rfl fun w _ => by
    by_cases hw : traceGood good 0 g w <;> simp [f,hw,bit]

theorem actual_gate_probability_complement {W : Type*} (D : OutcomeLaw W) (p : W → Bool) :
    prob D p + prob D (fun w => !p w) = 1 := by
  unfold prob
  rw [←Finset.sum_add_distrib, ←D.total]
  apply Finset.sum_congr rfl
  intro w _
  cases hw : p w <;> simp [bit,hw]

theorem traceGood_pointwise_mono {good₁ good₂ : ℕ → Graph → Prop}
    (h : ∀ i G, good₁ i G → good₂ i G)
    (k i : ℕ) (G : Graph) (w : PrefixTrace k) :
    traceGood good₁ i G w → traceGood good₂ i G w := by
  induction k generalizing i G with
  | zero => exact h i G
  | succ k ih =>
    rintro ⟨hhere,hsome,hRest⟩
    exact ⟨h i G hhere,hsome,ih _ _ _ hRest⟩

theorem guarded_rank_pass_mono (T : Finset Offer) (steps : ℕ) (g : Graph)
    (good₁ good₂ : ℕ → Graph → Prop) (h : ∀ i G, good₁ i G → good₂ i G) :
    prob (actualRankLaw T) (actualRankGate T steps g good₁) ≤
      prob (actualRankLaw T) (actualRankGate T steps g good₂) := by
  apply prob_mono_on
  intro w _ hw
  simp only [actualRankGate,decide_eq_true_eq] at hw ⊢
  exact traceGood_pointwise_mono h _ _ _ _ hw

theorem canonical_live_and_wheel_implies_base (n : ℕ) (a : ℝ) (i : ℕ) (G : Graph)
    (hG : canonicalLiveRowGuard n ((n:ℝ)^(-a)) i G ∧
      wheelGuard n (lowerCommonSteps n) (sharedWheelOrder-3) (lowerCommonM₀ n)
        ((n:ℝ)^(-a/4)) i G) :
    canonicalBaseGuard n (a/4) ((n:ℝ)^(-a)) i G := by
  obtain ⟨⟨hi,hS,hE⟩,hW⟩ := hG
  refine ⟨hS,hi,?_,?_⟩
  · intro e he
    have hx := abs_le.mp (hE e (List.mem_toFinset.mpr he))
    rw [←incidence_eq_edgeHitChoices,incidence_live_eq_tracking] at hx
    unfold wheelCutDensity wheelCutMass at hx
    exact ⟨by linarith,by linarith⟩
  · intro hAt x b hb
    subst i
    have hX : x.val < n := by
      have hx := x.property
      unfold graphEndpoints at hx
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
        have hh := (complete_accepted_geometry hS).2.2 e (List.mem_toFinset.mp he)
        exact heq ▸ hh.1.trans hh.2
      · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
        exact heq ▸ ((complete_accepted_geometry hS).2.2 e (List.mem_toFinset.mp he)).2
    have hb' : b ≤ sharedWheelOrder-3 := by omega
    have hw := (hW.resolve_left (lt_irrefl _)) ⟨x.val,hX⟩ b hb'
    rw [lowerCommonM₀_matches_completeMass,←lowerCommonD_matches_wheelDensity] at hw
    simpa only [neg_div] using hw.le

set_option maxHeartbeats 900000 in
theorem eventually_canonical_wheel_gate_from_live_rows {a : ℝ} (ha : 0 < a)
    (haThin : a ≤ 2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ,
      trackingHit (physicalCompleteOffers n) ∅ (fun v => lowerCommonSteps n ≤ v.index)
        (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
          (lowerCommonSteps n) (physicalCompleteTrackingState n) ≤ ρ →
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r => !actualRankGate
        (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (canonicalBaseGuard n (a/4) ((n:ℝ)^(-a))) r) ≤ ρ + (n:ℝ)⁻¹ := by
  let R := sharedWheelOrder-3
  have h := eventually_integerCut_guarded_wheel_prefix R ha haThin
    (show sharedCutEta < 1/2 by norm_num [sharedCutEta]) (show (0:ℝ) ≤ 3 by norm_num)
  filter_upwards [h,eventually_ge_atTop (R+1)] with n hW hn
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let G := canonicalLiveRowGuard n ((n:ℝ)^(-a))
  let W := wheelGuard n H R (lowerCommonM₀ n) ((n:ℝ)^(-a/4))
  let s := physicalCompleteTrackingState n
  have hState (z : TrackingState) (hz : G z.index z.graph) (_ : z.index < H) :
      z.graph.Nodup ∧ wheelCutMass (lowerCommonM₀ n) z.index = (z.graph.toFinset.card:ℝ) ∧
      (∀ e ∈ z.graph.toFinset,e.1 ≠ e.2) ∧
      (∀ t, Eligible z.graph t → t ∈ T) ∧
      (∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card:ℝ)-wheelCutDensity n (lowerCommonM₀ n) z.index|
          ≤ (n:ℝ)^(-a)*wheelCutDensity n (lowerCommonM₀ n) z.index) := by
    obtain ⟨_,hS,hR⟩ := hz
    have hs : physicalCompleteStateOK n z := hS
    exact ⟨hs.1,physicalCompleteStateOK_realMass hs,
      fun e he => (hs.2.2 e (List.mem_toFinset.mp he)).1.ne,
      fun t ht => physicalCompleteStateOK_pool hs ht,hR⟩
  intro ρ hρ
  have hWheel := hW T G s rfl ρ hState hρ
  change 1-ρ-(n:ℝ)*(R+1:ℕ)*(n:ℝ)^(-(3:ℝ)) ≤
    guardedQueryMass T ∅ (fun i g => G i g ∧ W i g) (fun _ => 1) H 0 g at hWheel
  have hPass := hWheel.trans_eq (actual_rank_gate_prob_eq_guarded_unit T H g
    (completeInitial_nodup n) (fun i g => G i g ∧ W i g)).symm
  have hMon := guarded_rank_pass_mono T H g (fun i g => G i g ∧ W i g)
    (canonicalBaseGuard n (a/4) ((n:ℝ)^(-a))) (canonical_live_and_wheel_implies_base n a)
  have hComp := actual_gate_probability_complement (actualRankLaw T)
    (actualRankGate T H g (canonicalBaseGuard n (a/4) ((n:ℝ)^(-a))))
  have hpay : (n:ℝ)*(R+1:ℕ)*(n:ℝ)^(-(3:ℝ)) ≤ (n:ℝ)⁻¹ := by
    have HN : ((R+1:ℕ):ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    calc
      _ ≤ (n:ℝ)*(n:ℝ)*(n:ℝ)^(-(3:ℝ)) := by gcongr
      _ = _ := by rw [←pow_two,←Real.rpow_natCast,←Real.rpow_add hn0]; norm_num [Real.rpow_neg_one]
  exact (show _ ≤ _ by linarith only [hPass,hMon,hComp,hpay])

end
end JSP960.BookJointSurvival.Timeline
