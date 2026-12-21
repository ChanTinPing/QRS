module

public import TrueFourCycleHigherOffUniformMaskPrice
public import TrueFourCycleHigherOffInducedEnabled
public import TrueFourCycleHigherOffReplicaRawRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline Filter
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def higherOffNativeRoster (T : Finset Offer) (g : Graph) (seen : Finset ℕ) : List Offer :=
  trimOffers (suffixCatalog T g) (higherOffInternalMask T seen)

theorem higher_off_native_roster_eligible (T : Finset Offer) (g : Graph) (seen : Finset ℕ)
    (U : Offer) (hU : U∈higherOffNativeRoster T g seen) : Eligible g U :=
  c4_suffix_catalog_eligible T g U ((mem_trim_iff _ _ _).mp hU).1

theorem higher_off_native_roster_enabled (T : Finset Offer) (g : Graph) (seen : Finset ℕ)
    (U : Offer) (hU : U∈higherOffNativeRoster T g seen) :
    enabled (within seen g.toFinset) U=true := by
  obtain ⟨hLive,hNo⟩ := (mem_trim_iff _ _ _).mp hU
  have hT : U∈T := by
    have hh := List.mem_toFinset.mpr hLive
    change U∈(suffixCatalog T g).toFinset at hh
    rw [show (suffixCatalog T g).toFinset=liveProposals T g by simp [suffixCatalog]] at hh
    exact (Finset.mem_filter.mp hh).1
  have hHost : faceEdges U⊆g.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (higher_off_native_roster_eligible T g seen U hU))
        e (mem_faceEdges.mp he))
  apply (higher_induced_seed_enabled_iff seen hHost).mpr
  exact fun hs => hNo (Finset.mem_filter.mpr ⟨hT,hs⟩)

theorem eventually_higher_off_one_roster_price_on_true_endpoint {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : Finset Offer) (g : Graph) (seen : Finset ℕ),
      seen.card≤4 → NativeTerminalEndpoint n a T g →
      (∀ U∈higherOffNativeRoster T g seen, Eligible g U ∧ enabled (within seen g.toFinset) U=true) ∧
      BannedPrivateUpper g (higherOffNativeRoster T g seen)
        (nativeTerminalDepth n) (nativeTerminalDepth n) (lowerCommonD n)
        (3*(n:ℝ)^(-a/4)) J := by
  filter_upwards [eventually_native_higher_off_four_root_price ha haε J] with n hPrice
  intro T g seen hSeen hG
  exact ⟨fun U hU => ⟨higher_off_native_roster_eligible T g seen U hU,
      higher_off_native_roster_enabled T g seen U hU⟩,
    hPrice T g seen hSeen hG⟩

#print axioms eventually_higher_off_one_roster_price_on_true_endpoint
end
end JSP960.TrueFourCycle
