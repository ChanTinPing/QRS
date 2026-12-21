module

public import TrueFourCycleNonincidentNativeLocalPay
public import TrueFourCycleNonincidentMaskedBannedUpper
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookPrivateCavity Filter
open JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Cutoff catalogue input for both tails. At any legal history, the exact
masked catalogue is a sub-roster of the live complete catalogue. Its
relative private probability takes the true endpoint rows and wheel,
not a new stochastic input. -/
theorem eventually_nonincident_native_catalogue_budget :
    ∀ᶠ n : ℕ in atTop,∀ {g : Graph} {z : Offer} {seed : Finset Edge} {y : ℕ}
      (hz : z∈physicalCompleteOffers n)
      (H : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g)
      (hLive : Eligible g z) (e f : HostEdge g)
      (hf : f.val∈faceEdges z) (hy : y∉faceVerts z)
      (hyE : y=e.val.1 ∨ y=e.val.2)
      (hSeed : seed⊆within (faceVerts z∪{y}) g.toFinset)
      (hFour : ({e.val.1,e.val.2,f.val.1,f.val.2}:Finset ℕ).card=4),
      let K := real_nonincident_native_config hz H hLive e f hf hy hyE hSeed hFour
      let k := nativeTerminalDepth n
      K.os.toFinset.card≤n^3 ∧
      (∀ e,(incidence K.os.toFinset e).card≤sharedUpperRows n) ∧
      BannedPrivateUpper g K.os k k (lowerCommonD n)
        (3*(n:ℝ)^(-nativeC4CutA/4)) (2+2*(19*40)) := by
  filter_upwards [eventually_native_masked_terminal_banned_private native_c4_cut_a_pos
    native_c4_cut_a_thin (2+2*(19*40)),native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hPrice hNums hn
  intro g z seed y hz H hLive e f hf hy hyE hSeed hFour K k
  obtain ⟨_,_,_,_,_,hk,_,_,_,_⟩ := hNums
  let full := suffixCatalog (physicalCompleteOffers n) g
  have hIn : K.os.toFinset⊆full.toFinset := by
    intro T ht
    exact List.mem_toFinset.mpr ((native_nonincident_mask_mem _ _ _ _).mp
      (List.mem_toFinset.mp ht)).1
  have hFull : full.toFinset⊆physicalCompleteOffers n := by
    intro T ht
    have ht' : T∈liveProposals (physicalCompleteOffers n) g := by simpa [full,suffixCatalog] using ht
    exact (Finset.mem_filter.mp ht').1
  refine ⟨(Finset.card_le_card (hIn.trans hFull)).trans (physicalCompleteOffers_card_le n),
    ?_,?_⟩
  · intro u
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hIn)).trans
      (H.rows native_c4_cut_a_pos.le hn u)
  · have hD : lowerCommonD n=wheelCutDensity n (n.choose 2:ℝ)
        (actualCut (1/10000000000:ℝ) n) := by
      simpa only [wheel_completeMass_choose,lowerCommonSteps,sharedCutEta] using
        lowerCommonD_matches_wheelDensity n
    have hMask : (faceVerts z∪{y}).card≤4 := by
      rw [show faceVerts z∪{y} = insert y (faceVerts z) by ext x; simp [or_comm],
        Finset.card_insert_of_not_mem hy,faceVerts_card]
    have hCal := hPrice g full K.os k k
      (c4_suffix_catalog_eligible _ _) hIn
      (fun u=>native_nonincident_mask_removed_rows full _ z hMask u.val)
      (fun t ht=>H.full_pool t ht)
      (fun u hu=>H.canonical u (List.mem_toFinset.mp hu)) H.bounded
      (fun u hu=>by simpa only [←hD] using (show
        |((edgeHitChoices full.toFinset u).card:ℝ)-lowerCommonD n|≤_ from
        by simpa [full,suffixCatalog] using H.live u hu))
      (by simpa [lowerCommonM₀,lowerCommonSteps,sharedCutEta] using H.wheels)
      (by simpa only [←hD] using hk) le_rfl
    simpa only [←hD] using hCal

end
end JSP960.TrueFourCycle
