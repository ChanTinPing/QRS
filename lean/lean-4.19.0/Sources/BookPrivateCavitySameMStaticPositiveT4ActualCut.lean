module

public import BookPrivateCavityIntegerSuperWheel
public import BookJointSurvivalCanonicalWheelGate
public import RemovalTerminalLawEarlyTrackingBFLRoleUniformPrefix
public import BookPrivateCavityBFLStripeTransfer
public import BookPrivateCavityBFLStripeBootstrap
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation AnnealFixed RankPermutation Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
set_option maxHeartbeats 900000 in
theorem t4_eventually_actual_superwheel_gate {a : ℝ} (ha : 0 < a)
    (haThin : a ≤ 2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop, ∀ (extra : ℕ→Graph→Prop) (ρ : ℝ),
      trackingHit (physicalCompleteOffers n) ∅ (fun v => lowerCommonSteps n ≤ v.index)
        (fun v => ¬(canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph ∧ extra v.index v.graph))
          (lowerCommonSteps n) (physicalCompleteTrackingState n) ≤ ρ →
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r => !actualRankGate
        (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (fun i G => (canonicalLiveRowGuard n ((n:ℝ)^(-a)) i G ∧ extra i G) ∧
          wheelGuard n (lowerCommonSteps n) (sharedWheelOrder-3) (lowerCommonM₀ n) ((n:ℝ)^(-a/4)) i G) r) ≤
        ρ + (n:ℝ)*(sharedWheelOrder-3+1:ℕ)*(n:ℝ)^(-Real.log n) := by
  let R := sharedWheelOrder-3
  have h := eventually_integerCut_logSquared_wheel_prefix R ha haThin
    (show sharedCutEta < 1/2 by norm_num [sharedCutEta])
  filter_upwards [h] with n hW
  intro extra
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let G (i : ℕ) (G : Graph) := canonicalLiveRowGuard n ((n:ℝ)^(-a)) i G ∧ extra i G
  let W := wheelGuard n H R (lowerCommonM₀ n) ((n:ℝ)^(-a/4))
  let s := physicalCompleteTrackingState n
  have hState (z : TrackingState) (hz : G z.index z.graph) (_ : z.index < H) :
      z.graph.Nodup ∧ wheelCutMass (lowerCommonM₀ n) z.index = (z.graph.toFinset.card:ℝ) ∧
      (∀ e ∈ z.graph.toFinset,e.1 ≠ e.2) ∧
      (∀ t, Eligible z.graph t → t ∈ T) ∧
      (∀ e ∈ z.graph.toFinset,
        |((edgeHitChoices (liveProposals T z.graph) e).card:ℝ)-wheelCutDensity n (lowerCommonM₀ n) z.index|
          ≤ (n:ℝ)^(-a)*wheelCutDensity n (lowerCommonM₀ n) z.index) := by
    obtain ⟨_,hS,hR⟩ := hz.1
    have hs : physicalCompleteStateOK n z := hS
    exact ⟨hs.1,physicalCompleteStateOK_realMass hs,
      fun e he => (hs.2.2 e (List.mem_toFinset.mp he)).1.ne,
      fun t ht => physicalCompleteStateOK_pool hs ht,hR⟩
  intro ρ hρ
  have hWheel := hW T G s rfl ρ hState hρ
  change 1-ρ-(n:ℝ)*(R+1:ℕ)*(n:ℝ)^(-Real.log n) ≤
    guardedQueryMass T ∅ (fun i g => G i g ∧ W i g) (fun _ => 1) H 0 g at hWheel
  have hPass := hWheel.trans_eq (actual_rank_gate_prob_eq_guarded_unit T H g
    (completeInitial_nodup n) (fun i g => G i g ∧ W i g)).symm

  have hComp := actual_gate_probability_complement (actualRankLaw T)
    (actualRankGate T H g (fun i g => G i g ∧ W i g))
  change prob (actualRankLaw T) (fun r=>!actualRankGate T H g (fun i g=>G i g ∧ W i g) r) ≤ _
  linarith only [hPass,hComp]

def t4PairCutGood (n : ℕ) (a : ℝ) (i : ℕ) (G : Graph) : Prop :=
  ∀ u v : Fin n,u≠v →
    |((allPairWedges (physicalCompleteOffers n) G (canonicalEdge u.val v.val)).card:ℝ)-
      sharedBFLD n i| ≤ (n:ℝ)^(-a)*sharedBFLD n i

set_option maxHeartbeats 1000000 in
theorem t4_eventually_live_pair_prefix_tail {a : ℝ} (ha : a<canonicalBFLGamma)
    (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅ (fun v=>lowerCommonSteps n≤v.index)
        (fun z=>¬(canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph ∧ t4PairCutGood n a z.index z.graph))
        (lowerCommonSteps n) (physicalCompleteTrackingState n) ≤ 2*(n:ℝ)^(-q) := by
  have hRows := eventual_physical_rows_from_stripe ha
    (fun n z=>sharedBFLStripe n canonicalBFLM canonicalBFLGamma z)
    (eventually_sharedBFL_liveRow_defect canonicalBFLM (by norm_num [canonicalBFLM])
      (by norm_num [canonicalBFLM]) canonicalBFLGamma)
  filter_upwards [hRows,eventually_bflRole_canonical_stripe_tail q hq,
    eventually_bflRole_canonical_all_pair_prefix a q ha hq] with n hR hS hP
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let s := physicalCompleteTrackingState n
  let G (z : TrackingState) := H≤z.index
  let A (z : TrackingState) := ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph
  let B (z : TrackingState) := ¬t4PairCutGood n a z.index z.graph
  have hAux := trackingHit_or T ∅ G A B H s
  have hBound : trackingHit T ∅ G B H s≤(n:ℝ)^(-q) := by
    refine (trackingHit_mono T ∅ G B _ (fun z h=>?_ ) H s).trans hP
    unfold B t4PairCutGood at h
    push Not at h
    exact h
  calc
    _ ≤ trackingHit T ∅ G (fun z=>A z ∨ B z) H s := by
      apply trackingHit_mono
      intro z hz
      exact not_and_or.mp hz
    _ ≤ _ := hAux
    _ ≤ _ := by linarith only [hR.trans hS,hBound]

theorem t4_superwheel_error_eventually (R : ℕ) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*(R+1:ℕ)*(n:ℝ)^(-Real.log n) ≤ (n:ℝ)^(-q) := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hh := (Real.tendsto_log_atTop.comp h).eventually_ge_atTop (q+2)
  filter_upwards [hh,eventually_ge_atTop (max 2 (R+1))] with n hL hN
  change q+2≤Real.log (n:ℝ) at hL
  have hn : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hR : ((R+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show R+1≤n by omega)
  calc
    _ ≤ (n:ℝ)*(n:ℝ)*(n:ℝ)^(-Real.log n) := by gcongr
    _ = (n:ℝ)^((2:ℝ)-Real.log n) := by
      rw [←pow_two,←Real.rpow_natCast,←Real.rpow_add hn0]
      norm_num [sub_eq_add_neg]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)

theorem t4_trackingHit_stop_mono (T : Finset Offer) (F : Finset Edge)
    (small large P : TrackingState→Prop) (n : ℕ) (s : TrackingState)
    (hMon : ∀ z,small z → large z) :
    trackingHit T F large P n s ≤ trackingHit T F small P n s := by
  induction n generalizing s with
  | zero => rw [trackingHit_zero,trackingHit_zero]
  | succ n ih =>
    by_cases hp : P s
    · rw [trackingHit_now T F large P _ _ hp,trackingHit_now T F small P _ _ hp]
    by_cases hL : large s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F large P _ _ hp hL]
      exact trackingHit_nonneg T F small P _ _
    have hS : ¬small s := fun h=>hL (Or.inl (hMon s h))
    have hLarge : ¬large s := fun h=>hL (Or.inl h)
    have hQ : (ordinaryChoices T s.graph F).Nonempty := by tauto
    rw [trackingHit_go T F large P _ _ hp hLarge hQ,trackingHit_go T F small P _ _ hp hS hQ]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _=>ih _)) (Nat.cast_nonneg _)

theorem t4_eventually_degree_prefix_tail (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅ (fun z=>sharedBFLH n≤z.index)
        (sharedBFLDegreeBad n canonicalBFLError) (sharedBFLH n) (physicalCompleteTrackingState n) ≤
          2*(n:ℝ)^(-q) := by
  have hDeg := eventually_sharedBFL_degree_before_strips canonicalBFLM
    (by norm_num [canonicalBFLM]) (by norm_num [canonicalBFLM])
    (γ:=canonicalBFLGamma) (γ':=canonicalBFLGamma') (η:=canonicalBFLError)
    (by norm_num [canonicalBFLGamma,canonicalBFLGamma',canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [canonicalBFLError,canonicalBFLGamma',canonicalBFLGamma,canonicalBFLM]) q
  filter_upwards [hDeg,eventually_bflRole_canonical_stripe_tail q hq] with n hd hs
  let T := physicalCompleteOffers n
  let H := sharedBFLH n
  let s := physicalCompleteTrackingState n
  let G (z : TrackingState) := H≤z.index
  let P (z : TrackingState) := ¬sharedBFLStripe n canonicalBFLM canonicalBFLGamma z
  let Q := sharedBFLDegreeBad n canonicalBFLError
  have hD : trackingHit T ∅ (fun z=>G z ∨ P z) Q H s ≤ (n:ℝ)^(-q) := by
    rw [sharedBFL_aux_stop_congr]
    exact hd
  have hS : trackingHit T ∅ (fun z=>G z ∨ Q z) P H s ≤ (n:ℝ)^(-q) :=
    (t4_trackingHit_stop_mono T ∅ G _ P H s (fun z h=>Or.inl h)).trans hs
  calc
    _ ≤ trackingHit T ∅ G (fun z=>P z ∨ Q z) H s :=
      trackingHit_mono T ∅ G Q _ (fun z h=>Or.inr h) H s
    _ ≤ _ := trackingHit_competing_guards T ∅ G P Q H s
    _ ≤ _ := by linarith only [hD,hS]

def t4DegreeCutGood (n i : ℕ) (G : Graph) : Prop := ¬sharedBFLDegreeBad n canonicalBFLError ⟨G,i,fun _=>0,fun _=>0⟩

theorem t4_eventually_cut_gate {a : ℝ} (ha0 : 0<a) (ha : a<canonicalBFLGamma)
    (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>!actualRankGate
        (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (fun i G => (canonicalLiveRowGuard n ((n:ℝ)^(-a)) i G ∧
          (t4PairCutGood n a i G ∧ t4DegreeCutGood n i G)) ∧
          wheelGuard n (lowerCommonSteps n) (sharedWheelOrder-3) (lowerCommonM₀ n)
            ((n:ℝ)^(-a/4)) i G) r) ≤ 5*(n:ℝ)^(-q) := by
  have haThin : a≤2*sharedCutEta := by
    refine ha.le.trans ?_
    norm_num [sharedCutEta,canonicalBFLGamma,canonicalBFLM]
  filter_upwards [t4_eventually_actual_superwheel_gate ha0 haThin,
    t4_eventually_live_pair_prefix_tail ha q hq,t4_eventually_degree_prefix_tail q hq,
    t4_superwheel_error_eventually (sharedWheelOrder-3) q] with n hW hR hD hE
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let s := physicalCompleteTrackingState n
  let cut (z : TrackingState) := H≤z.index
  let P (z : TrackingState) := ¬(canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph ∧
    t4PairCutGood n a z.index z.graph)
  let Q := sharedBFLDegreeBad n canonicalBFLError
  let extra (i : ℕ) (G : Graph) := t4PairCutGood n a i G ∧ t4DegreeCutGood n i G
  have hGate : trackingHit T ∅ cut
      (fun z=>¬(canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph ∧ extra z.index z.graph))
      H s ≤ 4*(n:ℝ)^(-q) := by
    calc
      _ ≤ trackingHit T ∅ cut (fun z=>P z ∨ Q z) H s := by
        apply trackingHit_mono
        intro z hz
        have hq' : Q z ↔ sharedBFLDegreeBad n canonicalBFLError
            ⟨z.graph,z.index,fun _=>0,fun _=>0⟩ := by cases z; rfl
        change ¬(_ ∧ (_ ∧ ¬_)) at hz
        rw [hq']
        change ¬(_ ∧ _) ∨ _
        tauto
      _ ≤ _ := trackingHit_or T ∅ cut P Q H s
      _ ≤ _ := by
        change trackingHit T ∅ cut P H s≤2*(n:ℝ)^(-q) at hR
        change trackingHit T ∅ cut Q H s≤2*(n:ℝ)^(-q) at hD
        linarith only [hR,hD]
  have h := hW extra _ hGate
  exact h.trans (by linarith only [hE])

end
end JSP960.BookPrivateCavity.SameM

