module

public import TrueFourCycleNativeSeedSixHost
@[expose] public section

/-! The rare raw-depth exception holds on the true disabled-seed slate
for all selectors simultaneously; no exponential union over selectors. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped BigOperators Topology List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def seedSixRaw (os : List Offer) (k : ℕ) (x : OfferType os×Fin 2→ℝ) : Prop :=
  Function.Injective x ∧ (∀ pick : Offer→Fin 2,
    ¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) k)

theorem seed_disabled_catalog_sublist (all : Finset Offer) (G : Graph) (T : Offer) :
    seedDisabledCatalog all G T <+ suffixCatalog all G := by
  unfold seedDisabledCatalog trimOffers
  exact List.filter_sublist

theorem eventually_native_seed_raw_failure {a : ℝ} (ha : 0≤a) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (all : Finset Offer) (G : Graph) (T : Offer),
      NativeTerminalEndpoint n a all G → all.card≤n^3 →
      let os := seedDisabledCatalog all G T
      let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
      (ν {x | ¬seedSixRaw os (nativeTerminalDepth n) x}).toReal ≤
        2*(n:ℝ)^(-q) := by
  filter_upwards [native_terminal_integer_bounds,eventually_native_terminal_raw_after_candidates q,
    eventually_ge_atTop (1:ℕ)] with n hI hRate hn
  intro all G T hG hCard os ν
  let k := nativeTerminalDepth n
  let b := sharedUpperRows n
  obtain ⟨_,_,hk,hb,_,_,_,_,_,_⟩ := hI
  have hSub : os.toFinset⊆(suffixCatalog all G).toFinset := fun t ht =>
    List.mem_toFinset.mpr ((seed_disabled_catalog_sublist all G T).subset (List.mem_toFinset.mp ht))
  have hRow (e : Edge) : (incidence os.toFinset e).card≤b :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans (hG.rows ha hn e)
  have hOs : os.toFinset.card≤n^3 := by
    apply (Finset.card_le_card hSub).trans
    rw [show (suffixCatalog all G).toFinset=liveProposals all G by simp [suffixCatalog]]
    exact (Finset.card_filter_le _ _).trans hCard
  have hOsR : (os.toFinset.card:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hOs
  have hMass := native_terminal_clock_gate_failure os k b hk hb hRow
  have hp : (nativeFin2Tape ⁻¹' {x | ¬seedSixRaw os k x}) ⊆
      {x | ¬nativeTerminalClockGate k x} := by
    intro r hr h
    exact hr ⟨nativeFin2Tape_injective r h.1,h.2.2⟩
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure
      (PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType os×Bool→ℝ)) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  change ((PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType os×Fin 2→ℝ))
    {x | ¬seedSixRaw os k x}).toReal ≤ _
  rw [←nativeFin2Tape_measure_preimage os]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hp)).trans (hMass.trans ?_)
  have hW := mul_le_mul_of_nonneg_right hOsR
    (show 0≤(6*(b:ℝ))^k/(k.factorial:ℝ) by positivity)
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hW.trans hRate) (by norm_num)

end
end JSP960.TrueFourCycle

