module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeTransport
public import TrueFourCycleOpenWedgeOnlyFaces
public import TrueFourCycleOpenWedgeExteriorMarkerCover
public import TrueFourCycleNativeLateLongExteriorCanonicalHost
@[expose] public section

/-! The chart geometry uses one dummy closing position, but its offer
pool and every paid real cavity row belong to the original graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.AllPairPool
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open Filter Set
open scoped Topology ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 20000000 in
theorem eventually_real_integer_open_wedge_host :
    ∀ᶠ n : ℕ in atTop,∀ (g : Graph) (T : Offer) {L v : ℕ} (vs : Fin (L+1)↪ℕ),
      (∀ i,v≠vs i) → 2≤L →
      let all := physicalCompleteOffers n
      let os := seedDisabledCatalog all g T
      let virtual := conePathClosure vs :: g
      let q := nativeTerminalDepth n
      let B := 2*q
      let seed := conePathCore v vs
      let seen := conePathVertices v vs
      let ban := nativeLongConeBan os seed
      NativeTerminalEndpoint n nativeC4CutA all g →
      (∀ i,vs i<n) →
      conePathClosure vs∉g.toFinset →
      faceEdges T=conePathSeed v vs →
      within seen virtual.toFinset=seed →
      ∀ t : Fin 3→ℝ,∃ cfg : OpenWedgeAnchoredPrefixHost Unit virtual os B q n
        (sharedUpperRows n) L v vs seed seen ban (lowerCommonD n),cfg.t=t := by
  classical
  have ha : 0<nativeC4CutA := native_c4_cut_a_pos
  have hThin : nativeC4CutA≤2*(1/10000000000:ℝ) := by
    simpa only [sharedCutEta] using native_c4_cut_a_thin
  filter_upwards [eventually_native_late_seed_disabled_paid_rows ha hThin 44] with n hCal
  intro g T L v vs hv hL all os virtual q B seed seen ban hG hIndexed hNo hT hAll t
  let d := conePathClosure vs
  have hVirt : virtual.toFinset=insert d g.toFinset := List.toFinset_cons
  have hSub : g.toFinset⊆virtual.toFinset := by
    rw [hVirt]
    exact Finset.subset_insert _ _
  have hReal (U : Offer) (hU : U∈os) : Eligible g U :=
    seed_disabled_catalog_eligible all g T U hU
  have hElig (U : Offer) (hU : U∈os) : Eligible virtual U := by
    rw [eligible_iff_edges]
    intro e he
    exact List.mem_toFinset.mp (hSub (List.mem_toFinset.mpr ((eligible_iff_edges.mp (hReal U hU)) e he)))
  have hNoFace (U : Offer) (hU : U∈os) : d∉faceEdges U := fun hh=>
    hNo (List.mem_toFinset.mpr ((eligible_iff_edges.mp (hReal U hU)) d (mem_faceEdges.mp hh)))
  have hLive : seed⊆virtual.toFinset := by
    intro e he
    exact (Finset.mem_filter.mp (hAll.symm ▸ he)).1
  have hNoNamed (j : Fin L) (U : Offer) (hU : faceVerts U={v,vs j.castSucc,vs j.succ}) :
      d∉faceEdges U := by
    rw [coneFace_exact_edges v vs hv U j hU]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (h|h|h)
    · exact conePathClosure_not_spoke v vs hv (Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,h.symm⟩)
    · exact conePathClosure_not_spoke v vs hv (Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,h.symm⟩)
    · exact conePathClosure_not_rim vs hL (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩)
  have hEx (j : Fin L) :
      ∃ U : OfferType os,faceVerts U.val={v,vs j.castSucc,vs j.succ} := by
    obtain ⟨U,hU⟩ := offer_exists_on_three v (vs j.castSucc) (vs j.succ) (hv _) (hv _).symm
      (fun he=>by
        have hh := congrArg Fin.val (vs.injective he)
        simp at hh)
    have hUlive : Eligible g U := by
      rw [eligible_iff_edges]
      intro e he
      have hh := hLive (cone_face_edges_inside_actual_core vs hv j U hU (mem_faceEdges.mpr he))
      rw [hVirt] at hh
      exact List.mem_toFinset.mp ((Finset.mem_insert.mp hh).resolve_left
        (fun hx=>hNoNamed j U hU (hx ▸ mem_faceEdges.mpr he)))
    have hUT : U≠T := by
      intro h
      exact hNoNamed j U hU (by rw [h,hT]; exact Finset.mem_insert_self _ _)
    have hUM : U∈os := (mem_trim_iff _ _ _).mpr
      ⟨List.mem_toFinset.mp (hG.full_pool U hUlive),by simpa using hUT⟩
    exact ⟨⟨U,List.mem_toFinset.mpr hUM⟩,hU⟩
  let τ (j : Fin L) : OfferType os := (hEx j).choose
  have hτ (j : Fin L) : faceVerts (τ j).val={v,vs j.castSucc,vs j.succ} := (hEx j).choose_spec
  have hτSeed (j : Fin L) : faceEdges (τ j).val⊆seed :=
    cone_face_edges_inside_actual_core vs hv j (τ j).val (hτ j)
  have hName (U : Offer) (hU : U∈os) (hCore : faceEdges U⊆seed) : ∃ j,(τ j).val=U := by
    obtain ⟨j,hj⟩ := only_declared_faces_contain_no_fake_closure v vs hv U hCore (hNoFace U hU)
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
  let sub := trimOffers os ban
  have hOldPool (R : Finset Offer) (U : Offer) (hU : U∈(trimOffers os R).toFinset) : Eligible g U :=
    hReal U ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1
  have hVirtPool (U : Offer) (hU : U∈sub.toFinset) : Eligible virtual U :=
    hElig U ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1
  have hAllPool (R : Finset Offer) (a : OfferType (trimOffers os R)) (e) (he : e∈a.val.edges) :
      e∈g.toFinset := List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hOldPool R a.val a.property)) e he)
  let C := physicalCatalog virtual sub.toFinset hVirtPool
  have hPaid := hCal all g hG T ban hTrim
  have hQ : q≤B := by unfold B; omega
  have hWidth (a : CutEdge virtual) : (C.offers a).card≤sharedUpperRows n := by
    by_cases he : a.val∈g.toFinset
    · let a₀ : CutEdge g := ⟨a.val,he⟩
      have hr : closureHostEdge hSub a₀=a := Subtype.ext rfl
      rw [←hr,(closure_physicalCatalog_child_transport hSub sub.toFinset (hOldPool ban) hVirtPool).1]
      exact hPaid.1 a₀
    · have hNil : C.offers a=∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨U,hU⟩
        exact he (hAllPool ban U a.val (mem_faceEdges.mp ((mem_physicalCatalog virtual sub.toFinset hVirtPool U a).mp hU)))
      rw [hNil,Finset.card_empty]
      exact Nat.zero_le _
  have hOmit (k : ℕ) (hk : k∈({q,q+1}:Finset ℕ)) (a : CutEdge virtual)
      (p : CutFace sub.toFinset) (hp : p∈C.offers a) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      C.omit (C.depthHit k) a p s≤2*benchmark (lowerCommonD n) s := by
    obtain ⟨f,_,hp₀,he⟩ := closure_omit_rate hSub sub.toFinset (hOldPool ban) hVirtPool k a p hp s
    exact he.le.trans (hPaid.2.1 k hk f p hp₀ s hs)
  have hSingleton (a : HostEdge virtual) (U : Offer) (hU : U∈os) (haU : a.val∈faceEdges U)
      (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      (callMass (rootCall (os:=sub) (L:=B) a {a}) (q+1) s).toReal≤2*benchmark (lowerCommonD n) s := by
    let f : HostEdge g := ⟨a.val,List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hReal U hU)) a.val (mem_faceEdges.mp haU))⟩
    have he : closureHostEdge hSub f=a := Subtype.ext rfl
    have h := closure_callMass hSub (hAllPool ban) (rootCall (os:=sub) (L:=B) a {f}) (q+1) s
    have hf := hPaid.2.2.1 B hQ f s hs
    have hh : closureCall hSub (rootCall (os:=sub) (L:=B) a {f})=rootCall a {a} := by
      simp [closureCall,rootCall,he]
    rw [hh] at h
    rw [h,physical_singleton_callMass_retag (hOldPool ban) f a f q hQ s hs]
    exact hf
  have hPair (R : Finset Offer)
      (hR : ∀ a : HostEdge virtual,(incidence (os.toFinset\(trimOffers os R).toFinset) a.val).card≤44)
      (a b : HostEdge virtual) (hab : a≠b) (U : Offer) (hU : U∈os)
      (hGone : U∉(trimOffers os R).toFinset) (hA : a.val∈faceEdges U) (hB : b.val∈faceEdges U)
      (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      callMass (rootCall (os:=trimOffers os R) (L:=B) () {a,b}) q s≤
        (4:ℝ≥0∞)*weightENN (lowerCommonD n) s := by
    let f : HostEdge g := ⟨a.val,List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hReal U hU)) a.val (mem_faceEdges.mp hA))⟩
    let j : HostEdge g := ⟨b.val,List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hReal U hU)) b.val (mem_faceEdges.mp hB))⟩
    have he : closureHostEdge hSub f=a := Subtype.ext rfl
    have hj : closureHostEdge hSub j=b := Subtype.ext rfl
    have hNe : f≠j := fun h=>hab (he.symm.trans ((congrArg (closureHostEdge hSub) h).trans hj))
    have h := closure_callMass hSub (hAllPool R)
      (rootCall (os:=trimOffers os R) (L:=B) () {f,j}) q s
    have hh : closureCall hSub (rootCall (os:=trimOffers os R) (L:=B) () {f,j})=rootCall () {a,b} := by
      simp [closureCall,rootCall,he,hj]
    rw [hh] at h
    rw [h]
    exact (hCal all g hG T R (fun u=>hR (closureHostEdge hSub u))).2.2.2 B hQ f j hNe U hGone hA hB s hs
  have hPort (j : Fin 3) : coneInitialPort v vs (canonicalSixConeMode j)∈seed := by
    have h0 : coneSpoke v vs 0∈seed := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩))
    have h1 : coneSpoke v vs (Fin.last L)∈seed := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last L,Finset.mem_univ _,rfl⟩))
    have h2 : d∈seed := Finset.mem_insert_self _ _
    unfold canonicalSixConeMode
    split
    · exact h0
    · split
      · exact h1
      · exact h2
  let f₀ : HostEdge virtual := ⟨coneSpoke v vs 0,hLive (hPort 0)⟩
  let f₁ : HostEdge virtual := ⟨coneSpoke v vs (Fin.last L),hLive (hPort 1)⟩
  let f₂ : HostEdge virtual := ⟨d,hLive (hPort 2)⟩
  let r (j : Fin 3) : Call Unit virtual os B :=
    rootCall () (if j=0 then {f₀} else if j=1 then {f₁} else {f₂})
  have hR (j : Fin 3) : (physicalCall (r j)).focus⊆seed ∧
      (r j).history.back=[] ∧ (r j).parent=none := by
    refine ⟨?_,rfl,rfl⟩
    have h := hPort j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;>
      simpa [r,physicalCall,physicalFocus,rootCall,canonicalSixConeMode,coneInitialPort,h0,h1,
        f₀,f₁,f₂,d] using h
  have hSup (j : Fin 3) : supportedFocus (r j) := by
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> simp [r,rootCall,supportedFocus,h0,h1]
  have hCanonical (a : Edge) (ha : a∈virtual.toFinset) : a.1<a.2 := by
    rw [hVirt] at ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · have hne : vs 0≠vs (Fin.last L) := fun he=>by
        have hh := congrArg Fin.val (vs.injective he)
        change 0=L at hh
        omega
      unfold d conePathClosure edge
      rcases lt_or_gt_of_ne hne with h|h
      · rw [min_eq_left h.le,max_eq_right h.le]
        exact h
      · rw [min_eq_right h.le,max_eq_left h.le]
        exact h
    · exact hG.canonical a (List.mem_toFinset.mp ha)
  have hBounded (a : Edge) (ha : a∈virtual.toFinset) : a.2<n := by
    rw [hVirt] at ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · change max (vs 0) (vs (Fin.last L))<n
      exact max_lt (hIndexed 0) (hIndexed (Fin.last L))
    · exact hG.bounded a ha
  exact ⟨{
    init := hElig
    tau := τ
    tauVerts := hτ
    tauSeed := hτSeed
    r := r
    t := t
    roots := hR
    singleFocus := hSup
    canonical := hCanonical
    bound := hBounded
    induced := hAll
    hBan := hBan
    width := hWidth
    oldPrice := hPair
    omittedRate := hOmit
    singleRate := hSingleton
    namesExhaust := hName
    e₀ := f₀
    e₁ := f₁
    e₂ := f₂
    h0 := rfl
    h1 := rfl
    h2 := rfl
    port := hPort
    labels := fun _=>()
    literalRoots := rfl },rfl⟩

end
end JSP960.TrueFourCycle
