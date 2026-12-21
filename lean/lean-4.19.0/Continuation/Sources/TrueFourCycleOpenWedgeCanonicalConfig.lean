module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeActualHost
public import TrueFourCycleOpenWedgeExteriorCanonicalSum
public import TrueFourCycleOpenWedgeNamedCanonicalSum
@[expose] public section

/-! Deterministic native configuration, on the genuine accepted
prefix. The virtual closing edge never enters the real list of
offers. Named pivot sheets need an unused typed address, not a
competitor of the dummy edge. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter Set
open scoped Topology ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def canonicalNativeOpenWedgeOrdinaryCfg (n : ℕ) (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ)
    (t : Fin 3→ℝ) : OpenWedgeOrdinaryActualCfg n T L v vs := by
  classical
  intro h
  let g := host (physicalCompleteGraph n) h
  let virtual := conePathClosure vs::g
  let os := seedDisabledCatalog (physicalCompleteOffers n) g T
  let q := nativeTerminalDepth n
  let seed := conePathCore v vs
  let seen := conePathVertices v vs
  let ban := nativeLongConeBan os seed
  let C := OpenWedgeAnchoredPrefixHost Unit virtual os (2*q) q n (sharedUpperRows n) L v vs
    seed seen ban (lowerCommonD n)
  exact if 2≤L ∧ (∀ i,v≠vs i) ∧ (∀ i,vs i<n) ∧
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g ∧
      conePathClosure vs∉g.toFinset ∧ faceEdges T=conePathSeed v vs ∧
      within seen virtual.toFinset=seed then
    if hw : ∃ cfg : C,cfg.t=t then some hw.choose else none
  else none

theorem eventually_canonical_native_open_wedge_ordinary_cfg_actual :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      2≤L → (∀ i,v≠vs i) → (∀ i,vs i<n) →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      conePathClosure vs∉g.toFinset → faceEdges T=conePathSeed v vs →
      within (conePathVertices v vs) (conePathClosure vs::g).toFinset=conePathCore v vs →
      ∃ X,canonicalNativeOpenWedgeOrdinaryCfg n T L v vs t h=some X ∧ X.t=t := by
  classical
  filter_upwards [eventually_real_integer_open_wedge_host] with n hC
  intro T L v vs t h g hL hv hV hG hNo hT hAll
  have hw := hC g T vs hv hL hG hV hNo hT hAll t
  unfold canonicalNativeOpenWedgeOrdinaryCfg
  dsimp only
  rw [if_pos ⟨hL,hv,hV,hG,hNo,hT,hAll⟩,dif_pos hw]
  exact ⟨hw.choose,rfl,hw.choose_spec⟩

theorem actual_open_wedge_named_placeholder_exists
    {g : Graph} {os : List Offer} {B q n D L v : ℕ} {κ : ℝ} {seed : Finset Edge}
    {seen : Finset ℕ} {ban : Finset Offer} (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (hL : 0<L) (hQ : q≤B) (hκ : 1024≤κ)
    (x : OpenWedgeAnchoredPrefixHost Unit g os B q n D L v vs seed seen ban κ) :
    Nonempty (Address Unit g (trimOffers os ban) B) := by
  classical
  let i : Fin L := ⟨0,hL⟩
  let T := x.tau i
  let live := named_cone_host_ports_live x.init v vs hv x.tau x.tauVerts
  let e := canonicalConePaidTag v vs false i (live false i) true
  have hE : e.val∈faceEdges T.val :=
    coneIncomingCharge_subset_gate v vs hv false T.val i (x.tauVerts i)
      (canonical_cone_paid_tag_mem v vs false i (live false i) true)
  have hUnit : (1:ℝ)∈Icc 0 1 := by norm_num
  have hS := x.singleRate e T.val (List.mem_toFinset.mp T.property) hE 1 hUnit
  let c := rootCall (os:=trimOffers os ban) (L:=B) e {e}
  by_contra hNone
  have hEmpty : (catalog c).toFinset=∅ := Finset.not_nonempty_iff_eq_empty.mp (by
    rintro ⟨o,_⟩
    exact hNone ⟨⟨rootCall () {e},o.2⟩⟩)
  have hJ : c.history.back.length+q≤B := by simpa [c,rootCall,History.empty] using hQ
  have hMass := full_factors c q hJ 1
  have hNil : catalog c = [] := (List.toFinset_eq_empty_iff _).mp hEmpty
  rw [hNil] at hMass
  change callMass c (q+1) 1 = 1 at hMass
  change (callMass c (q+1) 1).toReal≤2*benchmark κ 1 at hS
  rw [hMass,ENNReal.toReal_one] at hS
  have hNon : 0≤benchmark κ 1 := (benchmark_pos (by linarith : 0≤κ) hUnit.1).le
  have hSq := benchmark_sq (by linarith : 0≤κ) hUnit.1
  unfold JSP960.BookSingleSurvival.OffPathEnvelope.weight at hSq
  simp only [mul_one] at hSq
  have hW : (1+2*κ)⁻¹≤(1:ℝ)/2049 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hLo : (1:ℝ)/2≤benchmark κ 1 := by linarith
  have hm := mul_le_mul hLo hLo (by norm_num : (0:ℝ)≤1/2) hNon
  nlinarith

def canonicalNativeOpenWedgeNamedCfg (n : ℕ) (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ)
    (t : Fin 3→ℝ) : OpenWedgeNamedActualCfg n T L v vs := by
  classical
  intro h
  match canonicalNativeOpenWedgeOrdinaryCfg n T L v vs t h with
  | none => exact none
  | some y =>
    exact if hA : Nonempty (Address Unit _ _ (2*nativeTerminalDepth n)) then
      some (y,Classical.choice hA)
    else none

theorem eventually_canonical_native_open_wedge_named_cfg_actual :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      2≤L → (∀ i,v≠vs i) → (∀ i,vs i<n) →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      conePathClosure vs∉g.toFinset → faceEdges T=conePathSeed v vs →
      within (conePathVertices v vs) (conePathClosure vs::g).toFinset=conePathCore v vs →
      ∃ X,canonicalNativeOpenWedgeNamedCfg n T L v vs t h=some X ∧ X.1.t=t := by
  classical
  have hDlarge : ∀ᶠ n : ℕ in atTop,1024≤lowerCommonD n := by
    have hη := sharedCutEta_lower_admissible
    have hN := (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0<2*sharedCutEta by linarith [hη.1])).eventually_ge_atTop 1024))
    filter_upwards [hN,eventually_ge_atTop (12:ℕ)] with n hn h12
    exact hn.trans (integer_cut_polynomial_corridor hη.1.le (by norm_num [sharedCutEta]) h12).2.2.1
  filter_upwards [eventually_canonical_native_open_wedge_ordinary_cfg_actual,hDlarge] with n hC hD
  intro T L v vs t h g hL hv hV hG hNo hT hAll
  obtain ⟨y,hy,ht⟩ := hC T L v vs t h hL hv hV hG hNo hT hAll
  have hN := actual_open_wedge_named_placeholder_exists vs hv (show 0<L by omega)
    (show nativeTerminalDepth n≤2*nativeTerminalDepth n by omega) hD y
  unfold canonicalNativeOpenWedgeNamedCfg
  rw [hy]
  dsimp only
  rw [dif_pos hN]
  exact ⟨(y,Classical.choice hN),rfl,ht⟩

end
end JSP960.TrueFourCycle
