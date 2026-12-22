module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeCanonicalCovariance
public import TrueFourCycleOpenWedgeDirtyMass
@[expose] public section

/-! The literal cap discard matches the stamped moderate and
overflow counts summed over actual physical pivots. Extending that
finite sum to the complete offer roster only adds nonnegative errors. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem prefix_seed_disabled_offer_mem_complete {n : ℕ}
    (g : Graph) (T : Offer) (u : OfferType (seedDisabledCatalog (physicalCompleteOffers n) g T)) :
    u.val∈physicalCompleteOffers n := by
  have hSub := seed_disabled_catalog_sublist (physicalCompleteOffers n) g T
  have hu := hSub.subset (List.mem_toFinset.mp u.property)
  have hv : u.val∈liveProposals (physicalCompleteOffers n) g := by
    rw [←show (suffixCatalog (physicalCompleteOffers n) g).toFinset=
      liveProposals (physicalCompleteOffers n) g by simp [suffixCatalog]]
    exact List.mem_toFinset.mpr hu
  exact (Finset.mem_filter.mp hv).1

set_option maxHeartbeats 18000000 in
theorem eventually_native_open_wedge_cut_cost_expected :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (fake : Edge) (_hf : fake.1<fake.2) (_hfn : fake.2<n)
      (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∑ h∈Q.outcomes,Q.weight h*nativeOpenWedgeCutCostAtPrefix n T fake roots t h)≤
        23*(n:ℝ)^(-7/4:ℝ) := by
  classical
  filter_upwards [eventually_native_open_wedge_seed_dirty_mass,
    eventually_native_seed_raw_failure native_c4_cut_a_pos.le 20,
    eventually_canonical_native_C4_handoff,eventually_ge_atTop (1:ℕ)] with n hDirty hRaw hPhys hn
  intro T fake hf hfn roots t Q
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let good := nativeC4Strong n
  let G (h : PrefixTrace H) := host g h
  let os (h : PrefixTrace H) := seedDisabledCatalog all (G h) T
  let μ (h : PrefixTrace H) : Measure (OfferType (os h)×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let raw (h : PrefixTrace H) := {x : OfferType (os h)×Fin 2→ℝ | ¬seedSixRaw (os h) (nativeTerminalDepth n) x}
  let A (h : PrefixTrace H) := {x | traceGood good 0 g h ∧ x∈raw h}
  let W (p : ↑all) (h : PrefixTrace H) :=
    {x | traceGood good 0 g h ∧ x∈raw h∪nativeOpenWedgeDirtyByName n all (G h) T fake roots t p.val}
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hPoint (h : PrefixTrace H) :
      nativeOpenWedgeCutCostAtPrefix n T fake roots t h≤
        (1/2:ℝ)*∑ p : ↑all,((μ h (W p h)).toReal+(μ h (A h)).toReal) := by
    unfold nativeOpenWedgeCutCostAtPrefix
    dsimp only
    by_cases hg : traceGood good 0 g h
    · rw [ite_eq_left hg]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      let e : OfferType (os h)↪↑all :=
        ⟨fun u=>⟨u.val,prefix_seed_disabled_offer_mem_complete (G h) T u⟩,
          fun _ _ he=>Subtype.ext (congrArg (fun p : ↑all => p.val) he)⟩
      let f (p : ↑all) := (μ h (W p h)).toReal+(μ h (A h)).toReal
      have hSum := Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.univ.map e).subset_univ) (f:=f) (fun _ _ _=>by unfold f; positivity)
      rw [Finset.sum_map] at hSum
      simp only [f,W,A,hg,true_and,e] at hSum ⊢
      exact hSum
    · rw [ite_eq_right hg]
      positivity
  have hN1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hN : (0:ℝ)<n := by linarith
  have hCA : (Fintype.card (↑all):ℝ)≤(n:ℝ)^3 := by
    rw [Fintype.card_coe]
    exact_mod_cast completeTriangleRoster_card n
  have hA (h : PrefixTrace H) : (μ h (A h)).toReal≤2*(n:ℝ)^(-20:ℝ) := by
    by_cases hg : traceGood good 0 g h
    · have hEnd : nativeC4Strong n H (G h) := by
        simpa only [zero_add] using native_c4_trace_endpoint good h hg
      have hG := (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
      simp only [A,raw,hg,true_and]
      exact hRaw all (G h) T hG (completeTriangleRoster_card n)
    · simp [A,hg]
  have hAM : mixedClockMass Q μ A≤2*(n:ℝ)^(-20:ℝ) := by
    unfold mixedClockMass
    calc
      _≤∑ h∈Q.outcomes,Q.weight h*(2*(n:ℝ)^(-20:ℝ)) :=
        Finset.sum_le_sum (fun h hh=>mul_le_mul_of_nonneg_left (hA h) (Q.weight_nonneg h hh))
      _=_ := by rw [←Finset.sum_mul,Q.total,one_mul]
  have hAT : (∑ _ : ↑all,mixedClockMass Q μ A)≤2*(n:ℝ)^(-17:ℝ) := by
    calc
      _≤∑ _ : ↑all,2*(n:ℝ)^(-20:ℝ) := Finset.sum_le_sum (fun _ _=>hAM)
      _=(Fintype.card (↑all):ℝ)*(2*(n:ℝ)^(-20:ℝ)) := by simp
      _≤_ := (mul_le_mul_of_nonneg_right hCA (by positivity)).trans_eq (by
        rw [mul_left_comm,←Real.rpow_natCast,←Real.rpow_add hN]; congr 2; norm_num)
  have hWT : (∑ p : ↑all,mixedClockMass Q μ (W p))≤
      2*(n:ℝ)^(-17:ℝ)+40*(n:ℝ)^(-7/4:ℝ)+(n:ℝ)^(-31/2:ℝ) :=
    hDirty T fake hf hfn roots t
  have hFin :
      (∑ h∈Q.outcomes,Q.weight h*((1/2:ℝ)*∑ p : ↑all,
        ((μ h (W p h)).toReal+(μ h (A h)).toReal))) =
      (1/2:ℝ)*((∑ p : ↑all,mixedClockMass Q μ (W p))+
        (∑ _ : ↑all,mixedClockMass Q μ A)) := by
    unfold mixedClockMass
    simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm,mul_add]
    rw [Finset.sum_comm (s:=Q.outcomes),Finset.sum_comm (s:=Q.outcomes)]
  refine (Finset.sum_le_sum fun h hh=>mul_le_mul_of_nonneg_left (hPoint h) (Q.weight_nonneg h hh)).trans ?_
  rw [hFin]
  have h1 := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (-17:ℝ)≤-7/4)
  have h2 := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (-31/2:ℝ)≤-7/4)
  linarith only [hAT,hWT,h1,h2,Real.rpow_nonneg hN.le (-7/4)]

end
end JSP960.TrueFourCycle
