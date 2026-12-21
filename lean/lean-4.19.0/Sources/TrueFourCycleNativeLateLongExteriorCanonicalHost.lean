module

public import TrueFourCycleNativeLateLongDisabledRows
public import TrueFourCycleNativeLateLongCoreHost
@[expose] public section

/-! Actual shared-integer-cut configuration for every declared
induced long cone. All named and enlarged trimmed rows are
paid using the same physically seed-disabled catalogue. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeLongConeBan (os : List Offer) (seed : Finset Edge) : Finset Offer :=
  os.toFinset.filter (fun T=>faceEdges T⊆seed)

set_option maxHeartbeats 17000000 in
theorem eventually_real_integer_anchored_long_ordinary_host :
    ∀ᶠ n : ℕ in atTop,∀ (g : Graph) (T : Offer) {L v : ℕ} (vs : Fin (L+1)↪ℕ),
      ∀ (_hv : ∀ i,v≠vs i) (_hL : 3≤L),
      let all := physicalCompleteOffers n
      let os := seedDisabledCatalog all g T
      let q := nativeTerminalDepth n
      let B := 2*q
      let seed := conePathCore v vs
      let seen := conePathVertices v vs
      let ban := nativeLongConeBan os seed
      NativeTerminalEndpoint n nativeC4CutA all g →
      faceEdges T=conePathSeed v vs →
      within seen g.toFinset=seed →
      ∀ t : Fin 3→ℝ,∃ cfg : LongAnchoredPrefixHost Unit g os B q n (sharedUpperRows n) L v vs
        seed seen ban (lowerCommonD n),cfg.t=t := by
  classical
  have ha : 0<nativeC4CutA := native_c4_cut_a_pos
  have hThin : nativeC4CutA≤2*(1/10000000000:ℝ) := by
    simpa only [sharedCutEta] using native_c4_cut_a_thin
  filter_upwards [eventually_native_late_seed_disabled_paid_rows ha hThin 44] with n hCal
  intro g T L v vs hv hL all os q B seed seen ban hG hT hAll t
  have hLive : seed⊆g.toFinset := by
    intro e he
    exact (Finset.mem_filter.mp (hAll.symm ▸ he)).1
  let A := actual_planted_induced_open_cone hG vs hv (show 2≤L by omega) hT hLive
  let τ := A.offers
  have hτ (j : Fin L) : faceVerts (τ j).val={v,vs j.castSucc,vs j.succ} := A.vertices j
  have hτSeed (j : Fin L) : faceEdges (τ j).val⊆seed :=
    cone_face_edges_inside_actual_core vs hv j (τ j).val (hτ j)
  have hName (U : Offer) (hU : U∈os) (hCore : faceEdges U⊆seed) : ∃ j,(τ j).val=U := by
    have hTri := only_declared_path_faces_are_enabled v vs hv hL U (faceEdges T)
      (hT ▸ Finset.Subset.rfl) hCore
      (seed_disabled_catalog_enabled all g T U hU)
    obtain ⟨j,hj⟩ := hTri
    exact ⟨j,offer_eq_of_verts_eq ((hτ j).trans hj.symm)⟩
  have hBan (U : Offer) (hU : U∈os) : U∈ban↔faceEdges U⊆seed :=
    Finset.mem_filter.trans (and_iff_right (List.mem_toFinset.mpr hU))
  have hTrim (e : CutEdge g) : (incidence (os.toFinset\(trimOffers os ban).toFinset) e.val).card≤44 := by
    have hS : incidence (os.toFinset\(trimOffers os ban).toFinset) e.val⊆
        incidence (namedOldCoreTypes seed os.toFinset) e.val := by
      intro U hU
      obtain ⟨hRem,hEdge⟩ := Finset.mem_filter.mp hU
      obtain ⟨hU,hOut⟩ := Finset.mem_sdiff.mp hRem
      have hh : U∈ban := by
        by_cases hU₀ : U∈ban
        · exact hU₀
        · exact (hOut (List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr ⟨List.mem_toFinset.mp hU,hU₀⟩))).elim
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hU,(hBan U (List.mem_toFinset.mp hU)).mp hh⟩,hEdge⟩
    exact ((Finset.card_le_card hS).trans
      (open_cone_named_rows_card_le_two v vs hv (fun j=>(τ j).val) hτ seed os.toFinset
        (fun U hU=>hName U (List.mem_toFinset.mp hU)) e.val)).trans (by decide)
  have hPaid := hCal all g hG T ban hTrim
  have hQ : q≤B := by unfold B; omega
  have hPort (j : Fin 3) : coneInitialPort v vs (canonicalSixConeMode j)∈seed := by
    have h0 : coneSpoke v vs 0∈seed := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩))
    have h1 : coneSpoke v vs (Fin.last L)∈seed := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last L,Finset.mem_univ _,rfl⟩))
    have h2 : conePathClosure vs∈seed := Finset.mem_insert_self _ _
    unfold canonicalSixConeMode
    split
    · exact h0
    · split
      · exact h1
      · exact h2
  let r (j : Fin 3) : Call Unit g os B :=
    rootCall () (if j=0 then {A.first} else if j=1 then {A.last} else {A.close})
  have hR (j : Fin 3) : (physicalCall (r j)).focus⊆seed ∧ (r j).history.back=[] ∧ (r j).parent=none := by
    refine ⟨?_,rfl,rfl⟩
    have h := hPort j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;>
      simpa [r,physicalCall,physicalFocus,rootCall,canonicalSixConeMode,coneInitialPort,h0,h1,
        A.first_eq,A.last_eq,A.close_eq] using h
  have hSup (j : Fin 3) : supportedFocus (r j) := by
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> simp [r,rootCall,supportedFocus,h0,h1]
  let cfg : LongAnchoredPrefixHost Unit g os B q n (sharedUpperRows n) L v vs seed seen ban (lowerCommonD n) :=
    { init := seed_disabled_catalog_eligible all g T
      tau := τ
      tauVerts := hτ
      tauSeed := hτSeed
      r := r
      t := t
      roots := hR
      singleFocus := hSup
      canonical := fun e he=>hG.canonical e (List.mem_toFinset.mp he)
      bound := hG.bounded
      induced := hAll
      hBan := hBan
      width := hPaid.1
      oldPrice := fun assayBan hLoss=>(hCal all g hG T assayBan (fun e=>hLoss e)).2.2.2 B hQ
      omittedRate := hPaid.2.1
      singleRate := hPaid.2.2.1 B hQ
      namesExhaust := hName
      e₀ := A.first
      e₁ := A.last
      e₂ := A.close
      h0 := A.first_eq
      h1 := A.last_eq
      h2 := A.close_eq
      port := hPort
      labels := fun _=>()
      literalRoots := rfl }
  exact ⟨cfg,rfl⟩

end
end JSP960.TrueFourCycle

