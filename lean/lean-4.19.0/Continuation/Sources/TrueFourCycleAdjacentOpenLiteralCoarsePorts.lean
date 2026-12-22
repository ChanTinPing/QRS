module

-- Source only. Exact real-port coarse band on all active open core lengths,
-- independent from the short-path relative comparison.
public import TrueFourCycleAdjacentOpenLiteralPortRebase
public import TrueFourCycleNativeCorePortCoarseTail
public import TrueFourCycleNativeOpenCoreIncidences
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical Topology
noncomputable section

theorem adjacent_open_literal_coarse_banned_row {Root : Type*} {g : Graph} {os : List Offer}
    {B q n row L v : ℕ} {xs : Fin (L+1)↪ℕ} {κ : ℝ}
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=nativeLongConeBan os (conePathCore v xs)) (κ:=κ))
    (hV : ∀ i,v≠xs i) (e : Edge) :
    (incidence (os.toFinset\(trimOffers os (nativeLongConeBan os (conePathCore v xs))).toFinset) e).card≤2 := by
  let ban := nativeLongConeBan os (conePathCore v xs)
  have hB : os.toFinset\(trimOffers os ban).toFinset⊆namedOldCoreTypes (conePathCore v xs) os.toFinset := by
    intro U hU
    obtain ⟨h₀,h₁⟩ := mem_sdiff.mp hU
    have hIn : U∈ban := by
      by_cases hOut : U∈ban
      · exact hOut
      · exact False.elim (h₁ (List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr
          ⟨List.mem_toFinset.mp h₀,hOut⟩)))
    simpa only [ban,nativeLongConeBan,namedOldCoreTypes] using hIn
  have hI : incidence (os.toFinset\(trimOffers os ban).toFinset) e⊆
      incidence (namedOldCoreTypes (conePathCore v xs) os.toFinset) e := by
    intro U hU
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨hB h₀,h₁⟩
  refine (Finset.card_le_card hI).trans (open_cone_named_rows_card_le_two v xs hV
    (fun j=>(y.tau j).val) y.tauVerts _ _ ?_ e)
  intro U hU hUS
  exact y.namesExhaust U (List.mem_toFinset.mp hU) hUS

set_option maxHeartbeats 4500000 in
/-- The dummy closing edge has its exact neutral lifetime; every real
spoke and rim compares to the common nominal profile by the strict
coarse singleton theorem. No total ban-card or full relative field. -/
theorem eventually_adjacent_open_literal_coarse_ports :
    ∀ᶠ n : ℕ in atTop,∀ (g : Graph),
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      let all := physicalCompleteOffers n
      let q := nativeTerminalDepth n
      let d := q/2-1
      let D := lowerCommonD n
      ∀ (T : Offer) (L v : ℕ) (xs : Fin (L+1)↪ℕ)
        (_hV : ∀ j,v≠xs j) (_hL : 2≤L)
        (_hF : conePathClosure xs∉g.toFinset) (_hT : faceEdges T=conePathSeed v xs),
      let os := seedDisabledCatalog all g T
      let ban := nativeLongConeBan os (conePathCore v xs)
      ∀ y : OpenWedgeNativeConeCfg (Root:=Unit) (g:=conePathClosure xs::g) (os:=os)
        (B:=2*q) (q:=q) (n:=n) (row:=sharedUpperRows n) (v:=v) (xs:=xs) (ban:=ban) (κ:=D),
      ∀ t∈Icc (0:ℝ) 1,
        (∀ j : EffectivePathLifeKey L,
          offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban d
            (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) j)) t ≤
              2*benchmark D t) ∧
        offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban d y.e₂) t=1 := by
  have ha : 0<nativeC4CutA := by norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hThin : nativeC4CutA≤2*(1/10000000000:ℝ) := by
    norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  filter_upwards [eventually_native_core_port_coarse_tail ha hThin 2] with n hC
  intro g hG all q d D T L v xs hV hL hF hT os ban y t ht
  have hReal : conePathClosure xs∈faceEdges T := by
    rw [hT]
    exact mem_insert_self _ _
  have hInc : g.toFinset⊆(conePathClosure xs::g).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))
  have h₂ : t<2 := ht.2.trans_lt (by norm_num)
  have hDepth : q/2≤d+1 := by dsimp only [d]; omega
  have hCap : d≤2*q := by dsimp only [d]; omega
  have hRow (e : CutEdge g) :
      (incidence (os.toFinset\(trimOffers os ban).toFinset) e.val).card≤2 :=
    adjacent_open_literal_coarse_banned_row y hV e.val
  have hPort : ∀ j : EffectivePathLifeKey L,∃ e : HostEdge g,
      nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) j =
        closureHostEdge hInc e := open_wedge_native_path_ports_real g v xs hV hL hInc
    (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) (fun _=>rfl) (fun _=>rfl)
  constructor
  · intro j
    obtain ⟨e,he⟩ := hPort j
    rw [he,adjacent_open_real_lifetime_eq_real_tape all T _ hF hReal hInc (2*q) d ban e t h₂]
    have H := hC all g hG T ban hRow (2*q) d hDepth hCap e t ht
    change offLifetimeTail (nativeEffectivePortLifeLaw (os:=seedDisabledCatalog all g T) (B:=2*q)
      ban d e) t≤2*benchmark D t at H
    rw [open_wedge_seed_absent_from_real_suffix all g T _ hF hReal] at H
    exact H
  · exact open_wedge_virtual_closed_port_tail_one all T _ hF hReal ban (2*q) d y.e₂ y.h2 h₂

#print axioms eventually_adjacent_open_literal_coarse_ports
end
end JSP960.TrueFourCycle
