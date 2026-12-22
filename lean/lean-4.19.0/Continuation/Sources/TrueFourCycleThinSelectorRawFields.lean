module

public import TrueFourCycleThinNativeTapeConverse
public import TrueFourCycleIndependentOffShortSoleAliasActualReturnLocalArms
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The full actual raw paint deficit of all single-alias return
tags, read from the canonical lifted words at their input depth. -/
theorem off_thin_native_single_alias_raw_fields
    (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r k G)
    (hTag : let q := offNativeSelectedMarkedSector N d l r k M G base ⟨z,hZ⟩
      q=.returnOld ∨ q=.returnShort ∨ q=.returnLong) :
    let T := liveProposals (physicalCompleteOffers N) G
    z.1∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) ∧
    z.2.1.1.length=l ∧ z.2.1.2.length=r ∧
    (∀ i,DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<k) ∧
    degreeGateAllowedWord T z.1 none z.2.1.1 ∧
    degreeGateAllowedWord T z.1 none z.2.1.2 ∧
    (offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card+1=2+l+(r-k) := by
  intro T
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z hZ
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  have hDef : U.card-(U.image C.φ).card=1 := by
    unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector
      offOriginalMarkedSector offNativeExposureSector at hTag
    dsimp only at hTag
    rcases hTag with hOld|hShort|hLong
    · exact (off_second_return_old_iff _ _ _ _ _ _ _).mp hOld |>.2.2.2.1
    · exact (off_first_return_short_iff _ _ _ _ _ _ _).mp hShort |>.2.2.2.1
    · exact (off_first_return_long_iff _ _ _ _ _ _ _).mp hLong |>.2.2.2.1
  have hTyped : degreeGateTyped C T :=
    degree_gate_layers_typed (degreeGateCoverStart z.1.1 z.1.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) d
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hMN,hObj⟩ := Finset.mem_image.mp hX
  obtain ⟨hPair,_,_,hLL,hRR,hK⟩ := Finset.mem_filter.mp hMN
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hPair
  have heq : e=z.1 := congrArg Prod.fst hObj
  have hL := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hR := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  change m.1 = z.2.1.1 at hL
  change n.1 = z.2.1.2 at hR
  have hL' : z.2.1.1.length=l := hL ▸ hLL
  have hR' : z.2.1.2.length=r := hR ▸ hRR
  have hCut (i : ℕ) : DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<k := by
    simpa only [hL,hR] using hK i
  have hRawL : degreeGateAllowedWord T z.1 none z.2.1.1 := by
    simpa only [heq,hL] using ((degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm).1
  have hRawR : degreeGateAllowedWord T z.1 none z.2.1.2 := by
    simpa only [heq,hR] using ((degree_gate_direct_roster_spec T d e none n.1 n.2).mp hn).1
  have hRoot : degreeGatePaintEdge C.φ (0,1)=z.1 := by
    have hSort : z.1.1≤z.1.2 := heq ▸
      (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
      (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
      (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact Prod.ext (min_eq_left hSort) (max_eq_right hSort)
  have hSupport := off_short_native_pair_painted_footprint C hs T hTyped J.t J.u J.ht J.hu
  dsimp only at hSupport
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1=z.2.1.1 := congrArg Prod.fst J.addrLeft
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1=z.2.1.2 := congrArg Prod.fst J.addrRight
  rw [hW,hV,hRoot] at hSupport
  change U.image C.φ=offNativePairFootprint z.1 z.2.1.1 z.2.1.2 at hSupport
  have hCard := off_native_pair_formal_vertices_card C hs
    (degree_gate_unique_top_layers T _ _ base d) T hTyped (degreeGateBirthParent J.t)
    (degreeGateBirthParent J.u) (C.live J.t J.ht).1 (C.live J.u J.hu).1 k
  dsimp only at hCard
  rw [hW,hV] at hCard
  have hSize := hCard hCut
  rw [hL',hR'] at hSize
  change U.card=_ at hSize
  have hBound : (U.image C.φ).card≤U.card := Finset.card_image_le
  rw [hSupport] at hDef hBound
  exact ⟨heq ▸ he,hL',hR',hCut,hRawL,hRawR,by omega⟩


/-- Endpoints of any original allowed word are enrolled on its
actual physical footprint. -/
theorem off_thin_allowed_end_subset_footprint
    (T : Finset Offer) (e : Edge) (P : DegreeGateWord) (p : Option Offer)
    (h : degreeGateAllowedWord T e p P) :
    ({(degreeGateWordEnd e P).1,(degreeGateWordEnd e P).2}:Finset ℕ)⊆
      ({e.1,e.2}:Finset ℕ)∪offRawFaceVerts P := by
  induction P generalizing e p with
  | nil => simp [degreeGateWordEnd,offRawFaceVerts]
  | cons z P ih =>
    obtain ⟨τ,f⟩ := z
    obtain ⟨_,_,_,hf,_,hTail⟩ := h
    have hEnds := face_edge_endpoints (mem_faceEdges.mpr hf)
    have hfEnds : ({f.1,f.2}:Finset ℕ)⊆faceVerts τ := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hEnds.1
      · exact hEnds.2
    have hWord : degreeGateWordEnd e ((τ,f)::P)=degreeGateWordEnd f P := by
      simpa [degreeGateWordEnd] using degree_gate_word_end_append e [(τ,f)] P
    rw [hWord]
    exact (ih f (some τ) hTail).trans (by
      rw [offRawFaceVerts]
      exact (Finset.union_subset_union hfEnds (Finset.Subset.refl _)).trans Finset.subset_union_right)

theorem off_thin_anchor_paint_edge (C : DegreeGateCoverChart) (x : ℕ) (e : Edge)
    (hx : x∈offExposeEndpoints e) :
    degreeGatePaintEdge C.φ e=edge (C.φ x) (C.φ (offShortFormalOther x e)) := by
  simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · simp [degreeGatePaintEdge,offShortFormalOther,edge,canonicalEdge]
  · by_cases he : e.2=e.1
    · simp [degreeGatePaintEdge,offShortFormalOther,he,edge,canonicalEdge]
    · rw [edge_comm]
      simp [degreeGatePaintEdge,offShortFormalOther,he,edge,canonicalEdge]

theorem off_thin_atlas_reached_last
    (C : DegreeGateCoverChart) (x : ℕ) (e f : Edge) (W : List (Offer×Edge))
    (h : OffShortAtlasArm C e W f) :
    (C.φ (offShortFormalOther x e) ::
      W.map (fun a=>C.φ (offShortFormalOther x a.2))).getLast?=
      some (C.φ (offShortFormalOther x f)) := by
  induction h with
  | empty => rfl
  | @step τ g q V hτ hChild hArm ih =>
    cases V <;> simpa [List.getLast?] using ih


/-- Positive common history, including exact chart index zero.
The existing local atlas supplies the formal anchors. This theorem
reads them into the same masked physical endpoint tape used by the
long-arm count. Its short tag is just a classifier bound. -/
theorem off_thin_positive_native_selector_read_tape
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (z : DegreeGateHostMarkedObject) (hLong : 0<a+b)
    (hz : z∈offShortActualOldSelected N d k a b L B G base shared ∨
      z∈offShortActualFreshSelected N d k a b L B G base shared) :
    ∃ (D : OffShortRawParts) (x s t y : ℕ) (U V I : List ℕ),
      let PL := D.earlier++[(D.terminal,D.leftStart)]
      let PR := D.earlier++[(D.terminal,D.rightStart)]
      let F := offNativePairFootprint z.1 PL PR
      D.earlier.length=k ∧ PL++D.left=z.2.1.1 ∧ PR++D.right=z.2.1.2 ∧
      U.length=a ∧ V.length=b ∧
      OffShortAliasRimTrace x s U D.left ∧ OffShortAliasRimTrace x t V D.right ∧
      (s::U).getLast?=some y ∧ (t::V).getLast?=some y ∧
      degreeGateWordEnd z.1 PL=edge x s ∧ degreeGateWordEnd z.1 PR=edge x t ∧
      (s::U).dropLast++(t::V).reverse=(s::I)++[t] ∧ I.length+1=a+b ∧ F.card=3+k ∧
      let A := (s::I)++[t]
      A.IsChain (OffThinPhysicalLink G x) ∧
      (∀ (i j : ℕ) (hi : i<A.length) (hj : j<A.length), i<j →
        ¬(i=0 ∧ j=I.length+1) → A[i]≠A[j]) ∧
      (∀ (j : ℕ) (hj : j<A.length), 0<j → j<I.length+1 → A[j]∉F) := by
  have hRaw : ∃ hZ : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G,
      let q := offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1)
        (2*L+1) G base ⟨z,hZ⟩
      q=.returnOld ∨ q=.returnShort ∨ q=.returnLong := by
    rcases hz with hOld|hFresh
    · obtain ⟨hZ,_,_,_,_,hOld',_⟩ := off_short_old_actual_selected_mem N d k a b L B G base shared z hOld
      exact ⟨hZ,Or.inl hOld'⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hFresh
      exact ⟨w.property,Or.inr (Or.inl (Finset.mem_filter.mp hw).2.2.2.2.2.1)⟩
  obtain ⟨hZ,hSel⟩ := hRaw
  obtain ⟨_,hLeftLen,hRightLen,_,hAW,hAV,hFull⟩ :=
    off_thin_native_single_alias_raw_fields N d (k+1+a) (k+1+b) (k+1) (2*L+1) G base z hZ hSel
  obtain ⟨D,hDL,hDL',hDR',hPre,hShared,
    u,v,hu,hv,x,l,r,W,V,hAdrL,hAdrR,hBorn,hDef,
    hx,hy,hy',hNe,hMeet,hNeX,hW,hV,hWL,hVR,hxL,hxR,hxW,hxV,σ,hσ,hSig,hChildL,hChildR,hFaces⟩ :=
    off_short_actual_return_selected_local_arms N d k a b L B G base shared hSort z hz
  let T := liveProposals (physicalCompleteOffers N) G
  let f := degreeGateWordEnd z.1 D.earlier
  let C := degreeGateLayers T (degreeGateCoverStart f.1 f.2 base) (d-D.earlier.length)
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start f.1 f.2 base) (d-D.earlier.length)
  let s := C.φ (offShortFormalOther x l)
  let t := C.φ (offShortFormalOther x r)
  let U := W.map (fun p=>C.φ (offShortFormalOther x p.2))
  let V₀ := V.map (fun p=>C.φ (offShortFormalOther x p.2))
  let y := C.φ (offShortFormalOther x (degreeGateBirthParent u))
  let PL := D.earlier++[(D.terminal,D.leftStart)]
  let PR := D.earlier++[(D.terminal,D.rightStart)]
  have hL' : PL++D.left=z.2.1.1 := by
    simpa [PL,OffShortRawParts.leftWord,List.append_assoc] using hDL'
  have hR' : PR++D.right=z.2.1.2 := by
    simpa [PR,OffShortRawParts.rightWord,List.append_assoc] using hDR'
  have hExL : degreeGatePaintEdge C.φ l=D.leftStart := by
    have hAddr := off_short_old_atlas_arm_first_address C hs l (degreeGateBirthParent u) W hW
      (C.live u hu).1 D.terminal D.leftStart (by rw [hWL]; exact congrArg Prod.fst hAdrL)
    have hCurrent := degree_gate_address_current C hs l
      (off_short_old_atlas_arm_start_mem C l (degreeGateBirthParent u) W hW (C.live u hu).1)
    rw [hAddr] at hCurrent
    simpa [degreeGateWordEnd] using hCurrent.symm
  have hExR : degreeGatePaintEdge C.φ r=D.rightStart := by
    have hAddr := off_short_old_atlas_arm_first_address C hs r (degreeGateBirthParent v) V hV
      (C.live v hv).1 D.terminal D.rightStart (by rw [hVR]; exact congrArg Prod.fst hAdrR)
    have hCurrent := degree_gate_address_current C hs r
      (off_short_old_atlas_arm_start_mem C r (degreeGateBirthParent v) V hV (C.live v hv).1)
    rw [hAddr] at hCurrent
    simpa [degreeGateWordEnd] using hCurrent.symm
  have hEndPL : degreeGateWordEnd z.1 PL=edge (C.φ x) s := by
    unfold PL
    rw [degree_gate_word_end_append]
    simpa [degreeGateWordEnd] using hExL.symm.trans (off_thin_anchor_paint_edge C x l hxL)
  have hEndPR : degreeGateWordEnd z.1 PR=edge (C.φ x) t := by
    unfold PR
    rw [degree_gate_word_end_append]
    simpa [degreeGateWordEnd] using hExR.symm.trans (off_thin_anchor_paint_edge C x r hxR)
  have hTraceL : OffShortAliasRimTrace (C.φ x) s U D.left := by
    rw [←hWL]
    exact off_short_actual_atlas_arm_rim_readout C l _ W hW x hxL hxW
  have hTraceR : OffShortAliasRimTrace (C.φ x) t V₀ D.right := by
    rw [←hVR]
    exact off_short_actual_atlas_arm_rim_readout C r _ V hV x hxR hxV
  have hUL : U.length=a := by
    have h := congrArg List.length hL'
    simp [PL,hDL,hLeftLen,←off_short_alias_rim_trace_length _ _ _ _ hTraceL] at h
    omega
  have hVL : V₀.length=b := by
    have h := congrArg List.length hR'
    simp [PR,hDL,hRightLen,←off_short_alias_rim_trace_length _ _ _ _ hTraceR] at h
    omega
  have hL : (s::U).getLast?=some y := off_thin_atlas_reached_last C x l _ W hW
  have hR : (t::V₀).getLast?=some y := by
    have h := off_thin_atlas_reached_last C x r _ V hV
    exact h.trans (congrArg some hMeet.symm)
  have hPair : OffThinCommonPrefixPair PL PR := by
    by_cases hh : D.leftStart=D.rightStart
    · exact Or.inl (by simp [PL,PR,hh])
    · exact Or.inr ⟨D.earlier,D.terminal,D.leftStart,D.rightStart,hh,rfl,rfl⟩
  have hAW' : degreeGateAllowedWord T z.1 none (PL++D.left) := hL'.symm ▸ hAW
  have hAV' : degreeGateAllowedWord T z.1 none (PR++D.right) := hR'.symm ▸ hAV
  have hAL := ((degree_gate_allowed_word_append T z.1 none PL D.left).mp hAW').1
  have hAR := ((degree_gate_allowed_word_append T z.1 none PR D.right).mp hAV').1
  have hRootsL := off_thin_allowed_end_subset_footprint T z.1 PL none hAL
  have hRootsR := off_thin_allowed_end_subset_footprint T z.1 PR none hAR
  rw [hEndPL] at hRootsL
  rw [hEndPR] at hRootsR
  have hEdgeSet (a b : ℕ) : ({(edge a b).1,(edge a b).2}:Finset ℕ)={a,b} := by
    rcases le_total a b with h|h
    · rw [edge_of_le h]
    · rw [edge_comm,edge_of_le h,Finset.pair_comm]
  rw [hEdgeSet] at hRootsL hRootsR
  have hSubL : ({C.φ x,s}:Finset ℕ)⊆offNativePairFootprint z.1 PL PR :=
    hRootsL.trans Finset.subset_union_left
  have hSubR : ({C.φ x,t}:Finset ℕ)⊆offNativePairFootprint z.1 PL PR := by
    intro t ht
    have H := hRootsR ht
    unfold offNativePairFootprint
    simp only [Finset.mem_union] at H ⊢
    rcases H with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hFoot : (offNativePairFootprint z.1 (PL++D.left) (PR++D.right)).card+1=
      2+PL.length+U.length+V₀.length := by
    rw [hL',hR',hFull,hUL,hVL]
    simp [PL,hDL]
    omega
  obtain ⟨I,hIL,hJoin,hCount,hChain,hRepeat,hBan⟩ :=
    off_thin_native_words_read_masked_tape N G z.1 PL PR D.left D.right
      (C.φ x) s t y U V₀ hPair hAW' hAV' hEndPL hEndPR hTraceL hTraceR hL hR
      (by rwa [hUL,hVL]) hFoot hSubL hSubR
  exact ⟨D,C.φ x,s,t,y,U,V₀,I,hDL,hL',hR',hUL,hVL,hTraceL,hTraceR,hL,hR,
    hEndPL,hEndPR,hJoin,by rwa [hUL,hVL] at hIL,by simpa [PL,PR,hDL,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hCount,
    hChain,hRepeat,hBan⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
