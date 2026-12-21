module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshLocalField
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_short_fresh_mark_face_subset_of_read
    (τ : Offer) (j : Edge) (W : DegreeGateWord) (h : (τ,j)∈W) :
    faceVerts τ⊆offRawFaceVerts W := by
  induction W with
  | nil => simp at h
  | cons p W ih =>
    rcases List.mem_cons.mp h with he|he
    · subst p; exact Finset.subset_union_left
    · exact (ih he).trans Finset.subset_union_right

/-- Fresh full-support label gives a literal no-τ certificate
against both positive address cones. This is useful when reversing
a local port and clean trunk, before the selected bin is known. -/
theorem off_short_actual_fresh_raw_not_nested
    (e : Edge) (W V : DegreeGateWord) (τ : Offer)
    (hNe : W≠V) (t : ℕ) (ht : t∈faceVerts τ)
    (hFresh : t∉offNativePairFootprint e W V) :
    ¬DegreeGateClockCone (W,τ) (V,τ) ∧ ¬DegreeGateClockCone (V,τ) (W,τ) := by
  constructor
  · rintro (h|⟨j,A,h⟩)
    · exact hNe (congrArg Prod.fst h)
    · have hm : (τ,j)∈V := by dsimp only at h; rw [←h]; simp
      exact hFresh (Finset.mem_union_right _ (off_short_fresh_mark_face_subset_of_read τ j V hm ht))
  · rintro (h|⟨j,A,h⟩)
    · exact hNe (congrArg Prod.fst h).symm
    · have hm : (τ,j)∈W := by dsimp only at h; rw [←h]; simp
      exact hFresh (Finset.mem_union_left _
        (Finset.mem_union_right _ (off_short_fresh_mark_face_subset_of_read τ j W hm ht)))

/-- Recognition of the genuine short fresh return after reversing
a port. The actual ancestry/selector is not assumed by this
direction; it follows from precise raw one-defect and freshness. -/
theorem off_short_actual_fresh_selector_from_replayed_object
    (N d k a b M : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G)
    (hEnd : degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2)
    (hOne : (offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card+1=3+k+a+b)
    (hTip : degreeGateThird (degreeGateWordEnd z.1 z.2.1.1) z.2.2∈faceVerts z.2.2)
    (hFresh : degreeGateThird (degreeGateWordEnd z.1 z.2.1.1) z.2.2∉
      offNativePairFootprint z.1 z.2.1.1 z.2.1.2)
    (hShort : a+b<M) :
    offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1) M G base ⟨z,hZ⟩=.returnShort := by
  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d (k+1+a) (k+1+b) (k+1) G base z hZ
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  have hW := congrArg Prod.fst J.addrLeft
  have hV := congrArg Prod.fst J.addrRight
  change degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1=z.2.1.1 at hW
  change degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1=z.2.1.2 at hV
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hP,hObj⟩ := Finset.mem_image.mp hX
  obtain ⟨_,hNe,hType,hL,hR,hCut⟩ := Finset.mem_filter.mp hP
  have heq : e=z.1 := congrArg Prod.fst hObj
  have hWL := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hVR := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  change m.1=z.2.1.1 at hWL
  change n.1=z.2.1.2 at hVR
  have hLengths : z.2.1.1.length=k+1+a ∧ z.2.1.2.length=k+1+b :=
    by rw [←hWL,←hVR]; exact ⟨hL,hR⟩
  have hDistinct : z.2.1.1≠z.2.1.2 :=
    fun hh=>hNe (Prod.ext (hWL.trans (hh.trans hVR.symm)) hType)
  have hRoot : degreeGatePaintEdge C.φ (0,1)=z.1 := by
    have hSort : z.1.1≤z.1.2 := heq ▸
      (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact Prod.ext (min_eq_left hSort) (max_eq_right hSort)
  have hEq : (offExposeEndpoints (degreeGateBirthParent J.t)).image C.φ=
      (offExposeEndpoints (degreeGateBirthParent J.u)).image C.φ := by
    rw [off_short_old_actual_exposure_image C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1,
      off_short_old_actual_exposure_image C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1,hRoot,hW,hV,hEnd]
  have hTyped : degreeGateTyped C T :=
    degree_gate_layers_typed (degreeGateCoverStart z.1.1 z.1.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hCard := off_native_pair_formal_vertices_card C hs
    (degree_gate_unique_top_layers T _ _ base d) T hTyped (degreeGateBirthParent J.t)
    (degreeGateBirthParent J.u) (C.live J.t J.ht).1 (C.live J.u J.hu).1 (k+1)
  dsimp only at hCard
  rw [hW,hV] at hCard
  have hSize := hCard (fun i=>by simpa only [hWL,hVR] using hCut i)
  rw [hLengths.1,hLengths.2] at hSize
  change U.card=_ at hSize
  have hSupport := off_short_native_pair_painted_footprint C hs T hTyped J.t J.u J.ht J.hu
  dsimp only at hSupport
  rw [hW,hV,hRoot] at hSupport
  change U.image C.φ=offNativePairFootprint z.1 z.2.1.1 z.2.1.2 at hSupport
  have hDef : U.card-(U.image C.φ).card=1 := by rw [hSupport]; omega
  have hShare : ((offExposeEndpoints (degreeGateBirthParent J.t))∩
      (offExposeEndpoints (degreeGateBirthParent J.u))).Nonempty := by
    apply Classical.byContradiction
    intro h
    have hd : Disjoint (offExposeEndpoints (degreeGateBirthParent J.t))
        (offExposeEndpoints (degreeGateBirthParent J.u)) := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      exact h ⟨j,Finset.mem_inter.mpr ⟨hj,hj'⟩⟩
    have hD := (off_native_equal_actual_repeat_floor C hs J.t J.u J.ht J.hu hEq).1 hd
    change 2≤U.card-(U.image C.φ).card at hD
    omega
  have hThird : J.third=degreeGateThird (degreeGateWordEnd z.1 z.2.1.1) z.2.2 := by
    change degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent J.t)) z.2.2=_
    rw [←degree_gate_address_current C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1,hRoot,hW]
  have hNot : J.third∉U.image C.φ := by rw [hSupport,hThird]; exact hFresh
  have hNN := off_short_actual_fresh_raw_not_nested z.1 z.2.1.1 z.2.1.2 z.2.2 hDistinct _ hTip hFresh
  have hNested : offNativeNested C hs J.t J.u J.ht J.hu=false :=
    off_short_raw_nonnested_implies_typed C hs J.t J.u J.ht J.hu
      (by rw [J.addrLeft,J.addrRight]; exact hNN)
  have hLenL := degree_gate_chart_word_length C hs T hTyped (degreeGateBirthParent J.t) (C.live J.t J.ht).1
  have hLenR := degree_gate_chart_word_length C hs T hTyped (degreeGateBirthParent J.u) (C.live J.u J.hu).1
  rw [hW,hLengths.1] at hLenL
  rw [hV,hLengths.2] at hLenR
  unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector offOriginalMarkedSector
  change offNativeExposureSector C hs J.t J.u J.ht J.hu J.third (k+1) M
    (offNativeNested C hs J.t J.u J.ht J.hu)=.returnShort
  rw [hNested]
  exact off_native_short_exposure_selected C hs J.t J.u J.ht J.hu J.third (k+1) M
    hShare hEq hNot hDef (by omega)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
