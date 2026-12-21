module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeFiniteLength
public import TrueFourCycleOpenWedgeOwnerHull
public import TrueFourCycleOpenWedgeOnlyFaces
public import TrueFourCycleNativeForwardOwnedCore
public import TrueFourCycleNativeInitialPlantRoster
@[expose] public section

/-! The physical raw score needs at most two named legs on its
clean owner. The catalogue is only complete for available real
faces, so no spurious K4 closing face is admitted. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.AllPairPool
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

theorem actual_open_wedge_named_roster
    {L v : ℕ} (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i) (hL : 2≤L)
    (hInd : within (conePathVertices v xs) g.toFinset=conePathCore v xs)
    (hNo : ∀ U∈os,conePathClosure xs∉faceEdges U)
    (hPool : ∀ U : Offer,faceEdges U⊆g.toFinset→conePathClosure xs∉faceEdges U→U∈os)
    (ban : Finset Offer) (hBan : ∀ U∈os,U∈ban↔faceEdges U⊆conePathCore v xs) :
    ∃ τ : Fin L→OfferType os, (∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ}) ∧
      (∀ U∈os,U∈ban↔∃ j,(τ j).val=U) := by
  classical
  have hExist (j : Fin L) : ∃ U : OfferType os,faceVerts U.val={v,xs j.castSucc,xs j.succ} := by
    obtain ⟨U,hU⟩ := offer_exists_on_three v (xs j.castSucc) (xs j.succ) (hv _) (hv _).symm
      (fun he=>by
        have hh := congrArg Fin.val (xs.injective he)
        simp at hh)
    have hInside := cone_face_edges_inside_actual_core xs hv j U hU
    have hLive : faceEdges U⊆g.toFinset := by
      rw [←hInd] at hInside
      exact hInside.trans (Finset.filter_subset _ _)
    have hNot : conePathClosure xs∉faceEdges U := by
      rw [coneFace_exact_edges v xs hv U j hU]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (h|h|h)
      · exact conePathClosure_not_spoke v xs hv (h ▸ Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,rfl⟩)
      · exact conePathClosure_not_spoke v xs hv (h ▸ Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,rfl⟩)
      · exact conePathClosure_not_rim xs hL (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩)
    exact ⟨⟨U,List.mem_toFinset.mpr (hPool U hLive hNot)⟩,hU⟩
  let τ (i : Fin L) := (hExist i).choose
  have hτ (j : Fin L) : faceVerts (τ j).val={v,xs j.castSucc,xs j.succ} := (hExist j).choose_spec
  refine ⟨τ,hτ,?_⟩
  intro U hU
  rw [hBan _ hU]
  constructor
  · intro hCore
    obtain ⟨j,hj⟩ := only_declared_faces_contain_no_fake_closure v xs hv U hCore (hNo U hU)
    exact ⟨j,offer_eq_of_verts_eq ((hτ j).trans hj.symm)⟩
  · rintro ⟨j,rfl⟩
    exact cone_face_edges_inside_actual_core xs hv j (τ j).val (hτ j)

set_option maxHeartbeats 21000000 in
theorem nonzero_raw_open_wedge_owner_has_capped_length
    (hinit : ∀ U∈os,Eligible g U)
    (T : Offer) (v a c : ℕ) (hNo : ∀ U∈os,edge a c∉faceEdges U)
    (hPool : ∀ U : Offer,faceEdges U⊆g.toFinset→edge a c∉faceEdges U→U∈os)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (phys : OfferType os≃Fin m) (pivot : OfferType os) (q : ℕ) (hB : 0<B) (hQ : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (e : Fin 3→HostEdge g) (tag : Fin 3→Root) (hR : ∀ j,r j=rootCall (tag j) {e j})
    (he₀ : (e 0).val=edge v a) (he₁ : (e 1).val=edge v c) (he₂ : (e 2).val=edge a c)
    (x : RealKeys os Bool→ℝ) (F : OpenWedgeChartCore) :
    let P := actualPresentation Root g os B hinit
    let full := mixedTrace P q (List.ofFn (trueRawSixJob phys pivot r t x))
    OpenWedgeChartCore.owns T v (edge v a) (edge a c) P full F →
    literalNativeRawSixMark phys pivot q r t x≠0 → F.len≤2*q := by
  classical
  intro P full hOwn hNon
  obtain ⟨⟨hL,hV,hVerts,hForm,hInd,hFirst,hFake⟩,_,hClean⟩ := hOwn
  let xs := F.path
  let seed := conePathCore v xs
  let seen := conePathVertices v xs
  let ban := os.toFinset.filter (fun U=>faceEdges U⊆seed)
  have hBan (U : Offer) (hU : U∈os) : U∈ban↔faceEdges U⊆seed := by simp [ban,hU]
  obtain ⟨τ,hτ,hNamed⟩ := actual_open_wedge_named_roster xs hV hL hInd
    (fun U hU=>hFake ▸ hNo U hU) (fun U hU hn=>hPool U hU (hFake.symm ▸ hn)) ban hBan
  have hA : a=xs 0 := by
    rcases edge_eq_iff.mp hFirst with h|h
    · exact h.2
    · exact (hV 0 h.1).elim
  have hC : c=xs (Fin.last F.len) := by
    rcases edge_eq_iff.mp hFake with h|h
    · exact h.2
    · have hbad : xs 0=xs (Fin.last F.len) := hA.symm.trans h.1
      have hh := congrArg Fin.val (xs.injective hbad)
      change 0=F.len at hh
      omega
  have hRaw (j : Fin 3) : (physicalCall (r j)).focus={(e j).val} := by
    rw [hR]
    simp [rootCall,physicalCall,physicalFocus]
  have hF₀ : (physicalCall (r 0)).focus={coneSpoke v xs 0} := by
    simp only [hRaw,he₀,hA,coneSpoke]
  have hF₁ : (physicalCall (r 1)).focus={coneSpoke v xs (Fin.last F.len)} := by
    simp only [hRaw,he₁,hC,coneSpoke]
  have hFocus (j : Fin 3) : (physicalCall (r j)).focus⊆seed := by
    have hSeed : (e j).val∈conePathSeed v xs := by
      fin_cases j
      · change (e 0).val∈conePathSeed v xs
        rw [he₀,hA]; simp [conePathSeed,coneSpoke]
      · change (e 1).val∈conePathSeed v xs
        rw [he₁,hC]; simp [conePathSeed,coneSpoke]
      · change (e 2).val∈conePathSeed v xs
        rw [he₂,hFake]; simp [conePathSeed,xs]
    rw [hRaw]
    exact Finset.singleton_subset_iff.mpr (conePathSeed_subset_core v xs hSeed)
  have hStart (j : Fin 3) : (r j).history.back=[] ∧ (r j).parent=none := by rw [hR]; exact ⟨rfl,rfl⟩
  have hSup (j : Fin 3) : supportedFocus (r j) := by
    rw [hR]
    change ({e j}:Finset (HostEdge g)).card≤1
    simp
  let ord : EffectiveScopedBase g os B ban≃Fin (Fintype.card (EffectiveScopedBase g os B ban)) :=
    Fintype.equivFin _
  have hW := nonzero_owned_clean_physical_mark_has_routed_witness hinit seed seen ban
    hCanon hInd hBan phys ord pivot q hB hQ r t hFocus hStart hSup x
  dsimp only at hW
  rw [←literal_raw_six_ledger_is_scoped hinit seed ban phys pivot q r t x,
    ←literal_raw_six_mark_is_scoped seed ban phys pivot q r t x] at hW
  have hC' : extraSnapshot P seed seen full=∅ := by
    rw [hInd] at hClean
    exact hClean
  obtain ⟨u,_,hu⟩ := hW hC' hNon
  exact nonzero_clean_open_brace_length_le_open_wedge hinit ban v xs hV hL τ hτ hNamed
    (x∘scopedReplayClockPhysical ban) (groupedClockOrdinal (rawMarkerOf ban) phys ord)
    (groupedClockOrdinal (rawMarkerOf ban) phys ord u) q r t hF₀ hF₁ (hSup 0) (hSup 1)
    (e 2) (he₂.trans hFake) (tag 2) (hR 2) hu

end
end JSP960.TrueFourCycle
