module

-- Source-only: the canonical virtual-close configuration uses one unbanned real private field.
public import TrueFourCycleAdjacentOpenLiteralPortRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathFullSuffixSameField
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter MeasureTheory Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.FirstMoment JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 6500000 in
/-- One literal common field for all true spokes and rims of every short
canonical open path. Unlike the occupied source, the seed itself never
belongs to the real suffix, so the ban cardinal costs L, not L+1.
The fake closing edge retains its exact Dirac-at-two tail. -/
theorem eventually_adjacent_open_canonical_ports_same_field
    {a v c : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let all := physicalCompleteOffers n
      let os := suffixCatalog all g
      let D := lowerCommonD n
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let q := nativeTerminalDepth n
      let d := q/2-1
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        ∀ (T : Offer) (L z : ℕ) (xs : Fin (L+1)↪ℕ)
          (_hvtx : ∀ j,z≠xs j) (_hL : 2≤L)
          (_hf : conePathClosure xs∉g.toFinset) (_hT : faceEdges T=conePathSeed z xs),
          (L:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
          let os' := seedDisabledCatalog all g T
          let ban := nativeLongConeBan os' (conePathCore z xs)
          ∀ (y : OpenWedgeNativeConeCfg (Root:=Unit) (g:=conePathClosure xs::g) (os:=os')
            (B:=2*q) (q:=q) (n:=n) (row:=sharedUpperRows n) (v:=z) (xs:=xs) (ban:=ban) (κ:=D)),
          ∀ (t : ℝ),t∈Set.Icc 0 1 →
          (∀ j : EffectivePathLifeKey L,∃ e : HostEdge g,
            (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) j).val=e.val ∧
            |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban d
              (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) j)) t /
              Γ.survive (extendMap K) e t-1|≤61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)) ∧
          offLifetimeTail (nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban d y.e₂) t=1 := by
  filter_upwards [effective_proxy_full_suffix_same_field_relative ha haε hv hvε hc] with n hN
  intro r h g hg all os D Γ q d
  obtain ⟨K,hK,hPriv,hRel⟩:=hN r g hg
  refine ⟨K,hK,hPriv,?_⟩
  intro T L z xs hvtx hL hf hT hSize os' ban y t ht
  have hSub : ban⊆os'.toFinset := fun U hU=>(mem_filter.mp hU).1
  have hB : (ban.card:ℝ)≤L := by exact_mod_cast adjacent_open_cone_live_ban_card y hSub
  have hFake : conePathClosure xs∈faceEdges T := by
    rw [hT]
    exact mem_insert_self _ _
  have hInc : g.toFinset⊆(conePathClosure xs::g).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))
  have ht₂ : t<2 := ht.2.trans_lt (by norm_num)
  have hDepth : q/2≤d+1 := by dsimp only [d]; omega
  have hCap : d≤2*q := by dsimp only [d]; omega
  have hPort : ∀ j : EffectivePathLifeKey L,∃ e : HostEdge g,
      nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) j =
        closureHostEdge hInc e := open_wedge_native_path_ports_real g z xs hvtx hL hInc
    (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) (fun _=>rfl) (fun _=>rfl)
  constructor
  · intro j
    obtain ⟨e,he⟩ := hPort j
    refine ⟨e,congrArg Subtype.val he,?_⟩
    rw [he,adjacent_open_real_lifetime_eq_real_tape all T _ hf hFake hInc (2*q) d ban e t ht₂]
    exact hRel ban (hB.trans hSize) (2*q) d hCap hDepth e t ht
  · exact open_wedge_virtual_closed_port_tail_one all T _ hf hFake ban (2*q) d y.e₂ y.h2 ht₂

#print axioms eventually_adjacent_open_canonical_ports_same_field
end
end JSP960.TrueFourCycle
