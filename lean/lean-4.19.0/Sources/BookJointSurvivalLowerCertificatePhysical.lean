module

public import BookJointSurvivalLowerCertificateMargins
@[expose] public section

/-! The genuine smaller witness cutoff and full physical scanner now
construct every finite lower-book certificate, uniformly on the
actual enhanced host. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival LocalCavityCertificate FirstMoment MarkedReplay
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.Catalog JSP960.CodegreeMomentAssembly Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1100000 in
theorem eventually_physical_lower_input_from_enhanced {c u : ℝ} (hc : 0 < c)
    (hu : 0 < u) (huThin : u ≤ sharedCutEta) (δ : ℕ → ℝ)
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (base : ℕ → ℕ → Graph → Prop)
    (hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (physicalCompleteOffers n)
      (physicalCompleteGraph n) (base n)) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph, sharedEnhancedGuard n (base n) (lowerCommonSteps n) G →
      ∀ (J : Type) [Fintype J] [DecidableEq J] (v w : ℕ) (tip : J → ℕ)
          (hBook : ∀ j, watchedEdge v w tip j ∈ G.toFinset),
      Nonempty (LocalBookInput (physicalCompleteOffers n) G v w tip hBook (witnessDepth n) n
        (sharedLowerRows n) (lowerCommonD n)
        (((1-sharedLowerCavityError u n)*benchmark (lowerCommonD n) 1)^(2*Fintype.card J))) := by
  have hPure := shared_cut_pure_tracker_margins hc hu huThin δ hδ
  have hG : ∀ᶠ n : ℕ in atTop, CommonCutGraphData n sharedWheelOrder
      (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n)) (lowerCommonSteps n)
      u (lowerCommonD n) (δ n) (lowerCommonM₀ n) (lowerCommonEll n) (physicalCompleteOffers n)
      (physicalCompleteGraph n) (sharedEnhancedGuard n (base n)) := by
    filter_upwards [hBase,hPure] with n hb hp
    exact shared_enhanced_guard_graph_data c u (δ n) _ _ (base n) hb hp.hMass
  obtain ⟨hj,hj',k,hk⟩ := shared_wheel_analytic_parameters hu
  have hTr := shared_cut_tracker_from_common_graph_data hc hu huThin δ hδ 36 k hj hj' hk
    physicalCompleteOffers physicalCompleteGraph (fun n => sharedEnhancedGuard n (base n)) hG
  have hMar := eventually_shared_lower_certificate_margins hu huThin δ hδ
  filter_upwards [hTr,hMar,eventually_ge_atTop (2:ℕ)] with n hT hm hn
  intro G hG J iF iDec v w tip hBook
  let T := physicalCompleteOffers n
  let os := suffixCatalog T G
  let hw := suffixCatalog_eligible T G
  let D := lowerCommonD n
  let C := physicalCatalog G os.toFinset hw
  let fuel := sharedLowerFuel n
  let dep := witnessDepth n
  let P := (n:ℝ)^(u/16)
  let B := sharedLowerRows n
  let r := sharedLowerRadius u n
  let eps := sharedLowerCavityError u n
  have hp0 : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hos : os.toFinset = liveProposals T G :=
    JSP960.BookSingleSurvival.GlobalRankLaw.suffix_catalog_set T G
  obtain ⟨hCard,_,hSem,hCnt⟩ := hT.hBase G hG
  have hGG := (hT.hTrack.point _ _ hG).2.1
  have hFuel : Fintype.card (OfferType os) ≤ fuel+1 := by
    rw [show Fintype.card (OfferType os) = os.toFinset.card from Fintype.card_coe _,hos]
    exact hCard.trans (by unfold sharedUpperCandidates fuel sharedLowerFuel; omega)
  have hd : dep ≤ fuel+1 := by unfold dep fuel sharedLowerFuel; omega
  have hd0 : 0 < dep := by
    unfold dep witnessDepth
    exact Nat.ceil_pos.mpr (sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))))
  have hLab : ∀ O ∈ os, ∀ x ∈ faceVerts O, x < n := by
    intro O hO x hx
    have hm : O ∈ T := (Finset.mem_filter.mp (hos ▸ List.mem_toFinset.mpr hO)).1
    exact Finset.mem_range.mp (mem_physicalCompleteOffers.mp hm hx)
  have hc0 : ∀ e ∈ G.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ (δ n)*D := by
    intro f hf
    rw [hos,←incidence_eq_edgeHitChoices]
    exact hCnt ⟨f,hf⟩
  obtain ⟨hRow,hForce,hMin⟩ := physical_counts_from_live_guard G os.toFinset hw hm.hD hm.hδHalf hm.hFour hc0
  have hBnd : ∀ e : HostEdge G, (C.offers e).card ≤ B := by
    intro e
    apply (Nat.le_floor_iff (show 0 ≤ 2*D by exact mul_nonneg (by norm_num) hm.hD.le)).mpr
    exact (div_le_iff₀ hm.hD).mp (hRow e)
  have hSem' : ∀ t ∈ Set.Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ((-t) • physicalTransition G os.toFinset hw D)‖ ≤ P := by
    intro t ht
    simpa only [hos] using hSem t ht
  exact local_book_input_of_physical_stability T G hGG v w tip hBook fuel dep n B hFuel hd hd0 hLab
    D r (δ n) P (21/20) eps _ hm.hD hm.hr hm.hrQuarter hm.hδ₀ hp0 hSem' hBnd hForce hMin hm.hSmall
    (by norm_num) (by norm_num) hm.hN hm.hPair hm.hFail hm.hErr hm.hErrOne le_rfl

end
end JSP960.BookJointSurvival.Timeline
