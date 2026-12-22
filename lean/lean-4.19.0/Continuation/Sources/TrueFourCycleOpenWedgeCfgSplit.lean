module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOwnerCfg
public import TrueFourCycleOpenWedgeCanonicalConfig
public import TrueFourCycleNativeExteriorNamedSupport
public import TrueFourCycleOpenWedgeFullOrdinaryCanonical
public import TrueFourCycleOpenWedgeFullNamedCanonical
@[expose] public section

/-! Both exterior prices refer to the very same canonical cone
configuration. The named catalogue merely adds a dummy address
witness to the existing ordinary configuration; it never resamples
or changes the actual indexed faces, roots or cutoffs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v m dOrd : ℕ}
variable {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}

theorem actual_named_open_wedge_filtered_roster_is_word_image
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (hV : ∀ i,v≠xs i) :
    (Finset.univ.filter (fun U : OfferType os=>U.val∈ban)) =
      Finset.univ.map ⟨y.tau,y.named_injective hV⟩ := by
  classical
  ext U
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (y.ban_iff_named U.val (List.mem_toFinset.mp U.property)).mp h
    exact ⟨i,Subtype.ext hi⟩
  · rintro ⟨i,hi⟩
    exact (y.ban_iff_named U.val (List.mem_toFinset.mp U.property)).mpr ⟨i,congrArg Subtype.val hi⟩

set_option maxHeartbeats 9000000 in
theorem actual_open_wedge_exterior_split_with_named_word
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (hV : ∀ i,v≠xs i)
    (phys : OfferType os≃Fin m) (ord : EffectiveScopedBase g os B ban≃Fin dOrd) :
    let seed := conePathCore v xs
    let seen := conePathVertices v xs
    let μ : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (∑ u,(μ (effectiveCoreExteriorEvent y.init seed seen ban phys ord q y.r y.t u)).toReal)≤
      (∑ u,(μ (ordinaryEffectiveStoppedBraceLoss y.init seed seen ban phys ord q y.r y.t u)).toReal)+
      ∑ j,(μ (namedEffectiveStoppedBraceLoss y.init seed seen ban phys ord q y.r y.t (y.tau j))).toReal := by
  classical
  intro seed seen μ
  have h := native_effective_exterior_split y.init seed seen ban phys ord q y.r y.t (y.singleFocus 0)
  dsimp only at h
  rw [actual_named_open_wedge_filtered_roster_is_word_image y hV,Finset.sum_map] at h
  exact h

theorem canonical_native_open_wedge_named_cfg_reuses_ordinary
    (n : ℕ) (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n))
    (y : OpenWedgeAnchoredPrefixHost Unit (conePathClosure vs::host (physicalCompleteGraph n) h)
      (seedDisabledCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h) T)
      (2*nativeTerminalDepth n) (nativeTerminalDepth n) n (sharedUpperRows n) L v vs
      (conePathCore v vs) (conePathVertices v vs)
      (nativeLongConeBan (seedDisabledCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h) T)
        (conePathCore v vs)) (lowerCommonD n))
    (hY : canonicalNativeOpenWedgeOrdinaryCfg n T L v vs t h=some y)
    (hN : Nonempty (Address Unit (conePathClosure vs::host (physicalCompleteGraph n) h)
      (trimOffers
        (seedDisabledCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h) T)
        (nativeLongConeBan
          (seedDisabledCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h) T)
          (conePathCore v vs))) (2*nativeTerminalDepth n))) :
    ∃ w,canonicalNativeOpenWedgeNamedCfg n T L v vs t h=some (y,w) := by
  classical
  unfold canonicalNativeOpenWedgeNamedCfg
  rw [hY]
  dsimp only
  rw [dite_eq_left hN]
  exact ⟨Classical.choice hN,rfl⟩

end
end JSP960.TrueFourCycle
