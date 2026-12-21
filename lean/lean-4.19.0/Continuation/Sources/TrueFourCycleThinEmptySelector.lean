module

public import TrueFourCycleThinSelectorRawFields
public import TrueFourCycleIndependentOffShortSoleAliasCommonFormalBirth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- At truly empty common history a shared formal anchor cannot
have been born on a selected spine. Both spines start at the same
initial formal resource. -/
theorem off_thin_empty_common_anchor_initial
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : degreeGateUniqueBirthTop C) (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (x : ℕ) (hxL : x∈offExposeEndpoints e) (hxR : x∈offExposeEndpoints f)
    (hNo : ∀ i,¬DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i) :
    x≤1 := by
  rcases off_short_actual_endpoint_birth_on_spine C hs e he x hxL with h|⟨a,ha,haX⟩
  · exact h
  rcases off_short_actual_endpoint_birth_on_spine C hs f hf x hxR with h|⟨b,hb,hbX⟩
  · exact h
  have haT := (degree_gate_ancestral_births_geom C hs e he).1 (List.mem_toFinset.mpr ha)
  have hbT := (degree_gate_ancestral_births_geom C hs f hf).1 (List.mem_toFinset.mpr hb)
  have heq : a=b := hUnique a haT b hbT (haX.trans hbX.symm)
  subst b
  obtain ⟨i,hi,_⟩ := off_short_actual_common_formal_birth_shared_index C hs e f he hf a haT ha hb
  exact (hNo i hi).elim

/-- Raw finite data for an empty-history sole-alias pair. The paint
anchor is derived from the canonical lift before any rim is read. -/
theorem off_thin_empty_native_selector_arm_readout
    (N d l r M : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r 0 G)
    (hTag : let q := offNativeSelectedMarkedSector N d l r 0 M G base ⟨z,hZ⟩
      q=.returnOld ∨ q=.returnShort ∨ q=.returnLong) :
    ∃ (x s y : ℕ) (L R : List ℕ),
      z.1=edge x s ∧ L.length=l ∧ R.length=r ∧
      OffShortAliasRimTrace x s L z.2.1.1 ∧ OffShortAliasRimTrace x s R z.2.1.2 ∧
      (s::L).getLast?=some y ∧ (s::R).getLast?=some y := by
  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r 0 G base z hZ
  have hFields : ((offExposeEndpoints (degreeGateBirthParent J.t))∩
        (offExposeEndpoints (degreeGateBirthParent J.u))).Nonempty ∧
      (offExposeEndpoints (degreeGateBirthParent J.t)).image C.φ=
        (offExposeEndpoints (degreeGateBirthParent J.u)).image C.φ := by
    unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector
      offOriginalMarkedSector offNativeExposureSector at hTag
    dsimp only at hTag
    rcases hTag with hOld|hShort|hLong
    · obtain ⟨_,hShare,hEqual,_,_⟩ := (off_second_return_old_iff _ _ _ _ _ _ _).mp hOld
      exact ⟨of_decide_eq_true hShare,of_decide_eq_true hEqual⟩
    · obtain ⟨_,hShare,hEqual,_,_,_⟩ := (off_first_return_short_iff _ _ _ _ _ _ _).mp hShort
      exact ⟨of_decide_eq_true hShare,of_decide_eq_true hEqual⟩
    · obtain ⟨_,hShare,hEqual,_,_,_⟩ := (off_first_return_long_iff _ _ _ _ _ _ _).mp hLong
      exact ⟨of_decide_eq_true hShare,of_decide_eq_true hEqual⟩
  obtain ⟨he,hLenL,hLenR,hCut,hWL,hWR,hLoss⟩ :=
    off_thin_native_single_alias_raw_fields N d l r 0 M G base z hZ hTag
  let e := degreeGateBirthParent J.t
  let f := degreeGateBirthParent J.u
  let heC := (C.live J.t J.ht).1
  let hfC := (C.live J.u J.hu).1
  have hWordL : degreeGateResourceAddress C hs e heC=z.2.1.1 := congrArg Prod.fst J.addrLeft
  have hWordR : degreeGateResourceAddress C hs f hfC=z.2.1.2 := congrArg Prod.fst J.addrRight
  have hNo i :
      ¬ DegreeGateSharedIndex (degreeGateResourceAddress C hs e heC)
        (degreeGateResourceAddress C hs f hfC) i := by
    rw [hWordL,hWordR]
    exact fun H=>(Nat.not_lt_zero i) ((hCut i).mp H)
  have hDifferentWords : z.2.1.1≠z.2.1.2 := by
    intro h
    obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨m,n⟩,hMN,hObj⟩ := Finset.mem_image.mp hX
    obtain ⟨_,hmn,hType,_,_,_⟩ := Finset.mem_filter.mp hMN
    apply hmn
    exact Prod.ext ((congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj).trans
      (h.trans (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj).symm)) hType
  have hParents : e≠f := by
    intro h
    have hEq (u v : Edge) (hu : u∈C.graph) (hv : v∈C.graph) (huv : u=v) :
        degreeGateResourceAddress C hs u hu = degreeGateResourceAddress C hs v hv := by
      subst v
      rfl
    have hAddr := hEq e f heC hfC h
    exact hDifferentWords (hWordL.symm.trans (hAddr.trans hWordR))
  have hNe : offExposeEndpoints e≠offExposeEndpoints f := by
    intro h
    have ha : J.t.a∈offExposeEndpoints f := h ▸ (by simp [e,offExposeEndpoints,degreeGateBirthParent])
    have hb : J.t.b∈offExposeEndpoints f := h ▸ (by simp [e,offExposeEndpoints,degreeGateBirthParent])
    simp only [f,offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,
      Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact J.t.ab.ne (ha.trans hb.symm)
    · exact hParents (Prod.ext ha hb)
    · have h₁ := J.t.ab; have h₂ := J.u.ab; omega
    · exact J.t.ab.ne (ha.trans hb.symm)
  obtain ⟨x,hxE,hxF,_,_,_,_,hMeet,_⟩ :=
    off_short_old_ordered_formal_terminals C hs J.t J.u J.ht J.hu hNe hFields.1 hFields.2
  have hXL : x∈offExposeEndpoints e := by rw [hxE]; simp
  have hXR : x∈offExposeEndpoints f := by rw [hxF]; simp
  have hx := off_thin_empty_common_anchor_initial C hs (degree_gate_unique_top_layers T _ _ base d)
    e f heC hfC x hXL hXR hNo
  obtain ⟨W,hW,hPW⟩ := off_short_actual_atlas_address_suffix C hs (0,1) hs.root_mem
    z.2.1.1 e heC (by rw [degree_gate_resource_address_root]; exact hWordL)
  obtain ⟨V,hV,hPV⟩ := off_short_actual_atlas_address_suffix C hs (0,1) hs.root_mem
    z.2.1.2 f hfC (by rw [degree_gate_resource_address_root]; exact hWordR)
  obtain ⟨hxs,hXW⟩ := off_short_actual_atlas_anchor_persistence C (0,1) e W hW x hx hXL
  obtain ⟨_,hXV⟩ := off_short_actual_atlas_anchor_persistence C (0,1) f V hV x hx hXR
  let s := C.φ (offShortFormalOther x (0,1))
  let y := C.φ (offShortFormalOther x e)
  let L := W.map (fun a=>C.φ (offShortFormalOther x a.2))
  let R := V.map (fun a=>C.φ (offShortFormalOther x a.2))
  have hTraceL : OffShortAliasRimTrace (C.φ x) s L z.2.1.1 := by
    rw [←hPW]
    exact off_short_actual_atlas_arm_rim_readout C (0,1) e W hW x hxs hXW
  have hTraceR : OffShortAliasRimTrace (C.φ x) s R z.2.1.2 := by
    rw [←hPV]
    exact off_short_actual_atlas_arm_rim_readout C (0,1) f V hV x hxs hXV
  have hRoot : degreeGatePaintEdge C.φ (0,1)=z.1 := by
    have hSort := (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
      (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
      (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact Prod.ext (min_eq_left hSort) (max_eq_right hSort)
  exact ⟨C.φ x,s,y,L,R,hRoot.symm.trans (off_thin_anchor_paint_edge C x (0,1) hxs),
    (off_short_alias_rim_trace_length _ _ _ _ hTraceL).trans hLenL,
    (off_short_alias_rim_trace_length _ _ _ _ hTraceR).trans hLenR,
    hTraceL,hTraceR,off_thin_atlas_reached_last C x (0,1) e W hW,
    (off_thin_atlas_reached_last C x (0,1) f V hV).trans (congrArg some hMeet.symm)⟩


/-- Empty history: recover the exact masked closed rim from the two
native selectors on a single actual initial resource. -/
theorem off_thin_empty_native_selector_read_tape
    (N d l r M : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r 0 G) (hLong : 0<l+r)
    (hTag : let q := offNativeSelectedMarkedSector N d l r 0 M G base ⟨z,hZ⟩
      q=.returnOld ∨ q=.returnShort ∨ q=.returnLong) :
    ∃ (x s y : ℕ) (L R I : List ℕ), z.1=edge x s ∧
      L.length=l ∧ R.length=r ∧
      OffShortAliasRimTrace x s L z.2.1.1 ∧ OffShortAliasRimTrace x s R z.2.1.2 ∧
      (s::L).getLast?=some y ∧ (s::R).getLast?=some y ∧
      (s::L).dropLast++(s::R).reverse=(s::I)++[s] ∧ I.length+1=l+r ∧
      let A := (s::I)++[s]
      A.Chain' (OffThinPhysicalLink G x) ∧
      (∀ (i j : ℕ) (hi : i<A.length) (hj : j<A.length), i<j →
        ¬(i=0 ∧ j=I.length+1) → A[i]≠A[j]) ∧
      (∀ (j : ℕ) (hj : j<A.length), 0<j → j<I.length+1 → A[j]∉({x,s}:Finset ℕ)) := by
  obtain ⟨x,s,y,L,R,hRoot,hL,hR,hTraceL,hTraceR,hEndL,hEndR⟩ :=
    off_thin_empty_native_selector_arm_readout N d l r M G base z hZ hTag
  obtain ⟨he,hLenL,hLenR,_,hAW,hAV,hOne⟩ :=
    off_thin_native_single_alias_raw_fields N d l r 0 M G base z hZ hTag
  have hB : offNativePairFootprint z.1 [] []={x,s} := by
    rw [hRoot]
    simp only [offNativePairFootprint,offRawFaceVerts,Finset.union_empty]
    rcases le_total x s with h|h
    · rw [edge_of_le h]
    · rw [edge_comm,edge_of_le h,Finset.pair_comm]
  have hN : (offNativePairFootprint z.1 ([]++z.2.1.1) ([]++z.2.1.2)).card+1=
      2+([]:DegreeGateWord).length+L.length+R.length := by
    simpa only [List.nil_append,List.length_nil,hL,hR,Nat.sub_zero,Nat.add_zero] using hOne
  have hsub : ({x,s}:Finset ℕ)⊆offNativePairFootprint z.1 [] [] := hB.symm ▸ Finset.Subset.refl _
  obtain ⟨I,hI,hJoin,hBase,hEdges,hRep,hBan⟩ :=
    off_thin_native_words_read_masked_tape N G z.1 [] [] z.2.1.1 z.2.1.2 x s s y L R
      (Or.inl rfl) (by simpa using hAW) (by simpa using hAV)
      (by simpa [degreeGateWordEnd] using hRoot) (by simpa [degreeGateWordEnd] using hRoot)
      hTraceL hTraceR hEndL hEndR (by rwa [hL,hR]) hN hsub hsub
  rw [hB] at hBan
  exact ⟨x,s,y,L,R,I,hRoot,hL,hR,hTraceL,hTraceR,hEndL,hEndR,hJoin,by simpa [hL,hR] using hI,
    hEdges,hRep,hBan⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
