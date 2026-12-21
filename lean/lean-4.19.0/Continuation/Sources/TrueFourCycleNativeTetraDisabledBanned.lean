module

public import TrueFourCycleNativeLateTetraNamedRoster
public import TrueFourCycleNativeLateLongDisabledRows
@[expose] public section

/-! The extra seed face in the true disabled suffix costs exactly
one entry of row budget. Full-pool calibration remains attached to
the unmodified physical endpoint. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem banned_private_upper_seed_disabled {g : Graph} {all : Finset Offer} {B q J : ℕ}
    {D η : ℝ} (T₀ : Offer)
    (h : BannedPrivateUpper g (suffixCatalog all g) B q D η (J+1)) :
    BannedPrivateUpper g (seedDisabledCatalog all g T₀) B q D η J := by
  classical
  intro ban hJ
  have hCard (e : Edge) (he : e∈g.toFinset) : (incidence ({T₀}∪ban) e).card≤J+1 := by
    have hU : incidence ({T₀}∪ban) e=(incidence {T₀} e)∪(incidence ban e) := by
      unfold incidence
      exact Finset.filter_union _ _ _
    rw [hU]
    have hOne : (incidence {T₀} e).card≤1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
    have hBound : (incidence ban e).card≤J := hJ e he
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hOne hBound).trans_eq (Nat.add_comm 1 J))
  have hTrim : trimOffers (seedDisabledCatalog all g T₀) ban=trimOffers (suffixCatalog all g) ({T₀}∪ban) :=
    trimOffers_twice _ _ _
  dsimp only
  rw [hTrim]
  exact h ({T₀}∪ban) hCard

theorem eventually_native_tetra_disabled_banned_local :
    ∀ᶠ n : ℕ in atTop,∀ (g : Graph) (T₀ : Offer),
      let all := physicalCompleteOffers n
      let os := seedDisabledCatalog all g T₀
      let k := nativeTerminalDepth n
      NativeTerminalEndpoint n nativeC4CutA all g →
      BannedPrivateUpper g os (2*k) k (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) 40 := by
  have ha : 0<nativeC4CutA := native_c4_cut_a_pos
  have hThin : nativeC4CutA≤2*(1/10000000000:ℝ) := by
    simpa only [sharedCutEta] using native_c4_cut_a_thin
  filter_upwards [eventually_native_terminal_banned_private ha hThin 41,native_terminal_integer_bounds]
    with n hB hN
  intro g T₀ all os k hG
  obtain ⟨_,_,_,_,_,hk,_,_,_,_⟩ := hN
  let whole := suffixCatalog all g
  have hEqD : lowerCommonD n=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := rfl
  have hRows (e : Edge) (he : e∈g.toFinset) :
      |((edgeHitChoices whole.toFinset e).card:ℝ)-wheelCutDensity n (n.choose 2:ℝ)
        (actualCut (1/10000000000:ℝ) n)|≤(n:ℝ)^(-nativeC4CutA)*wheelCutDensity n
          (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    rw [←hEqD,show whole.toFinset=liveProposals all g from by simp [whole,suffixCatalog]]
    exact hG.live e he
  have hWhole := hB g whole (2*k) k (c4_suffix_catalog_eligible all g) hG.full_pool
    (fun e he=>hG.canonical e (List.mem_toFinset.mp he)) hG.bounded hRows hG.wheels
    (by rw [←hEqD]; exact hk) (by omega)
  rw [←hEqD] at hWhole
  exact banned_private_upper_seed_disabled T₀ hWhole

end
end JSP960.TrueFourCycle
