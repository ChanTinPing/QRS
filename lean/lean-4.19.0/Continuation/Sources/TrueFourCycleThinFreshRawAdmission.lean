module

public import TrueFourCycleThinFreshAtlas
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshReplayRecognition
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshCompleteRowAdmit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Join the two rim walks at their single meeting coordinate.
The left and right portions omit that coordinate. In particular,
a zero arm contributes the empty list, rather than a new birth. -/
def offThinSoleAliasJoinedRim (left : List ℕ) (meet : ℕ) (right : List ℕ) : List ℕ :=
  left ++ (meet :: right.reverse)

theorem off_thin_joined_rim_injective_at_split (l r : List ℕ) (y : ℕ)
    (l' r' : List ℕ) (y' : ℕ) (hlen : l.length = l'.length)
    (h : offThinSoleAliasJoinedRim l y r = offThinSoleAliasJoinedRim l' y' r') :
    l=l' ∧ y=y' ∧ r=r' := by
  have hl := congrArg (List.take l.length) h
  have hl' : l=l' := by
    simpa [offThinSoleAliasJoinedRim,hlen] using hl
  subst l'
  have ht : y::r.reverse=y'::r'.reverse := List.append_cancel_left h
  obtain ⟨hy,hr⟩ := List.cons.inj ht
  exact ⟨rfl,hy,by simpa using congrArg List.reverse hr⟩

/-- Exact split of a positive-length joined tape, with prescribed
ordered arm lengths. This is independent of the live-link test. -/
theorem off_thin_joined_rim_split (U : List ℕ) (a b : ℕ)
    (hU : U.length=a+b+1) :
    ∃! p : List ℕ × ℕ × List ℕ,
      p.1.length=a ∧ p.2.2.length=b ∧
      offThinSoleAliasJoinedRim p.1 p.2.1 p.2.2=U := by
  let A := U.take a
  have ha : A.length=a := by
    unfold A
    rw [List.length_take,hU]
    omega
  have hLen : (U.drop a).length=b+1 := by rw [List.length_drop,hU]; omega
  cases hD : U.drop a with
  | nil => simp [hD] at hLen
  | cons y B =>
    have hb : B.reverse.length=b := by simp [hD] at hLen; simp [hLen]
    have hJoin : offThinSoleAliasJoinedRim A y B.reverse=U := by
      simpa only [offThinSoleAliasJoinedRim,List.reverse_reverse,A,hD] using
        (List.take_append_drop a U)
    refine ⟨(A,y,B.reverse),⟨ha,hb,hJoin⟩,?_⟩
    rintro ⟨A',y',B'⟩ ⟨hA',_,hJoin'⟩
    obtain ⟨hA,hy,hB⟩ := off_thin_joined_rim_injective_at_split A' B' y'
      A B.reverse y (hA'.trans ha.symm) (hJoin'.trans hJoin.symm)
    exact Prod.ext hA (Prod.ext hy hB)

/-- The raw return recognizer with arbitrary literal common count.
The tag cutoff is only a classifier parameter. The signed grouping
subsequently uses its independent rectangle in ordered arm lengths. -/
theorem off_thin_fresh_selector_from_replayed_object
    (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r k G)
    (hkl : k≤l) (hkr : k≤r)
    (hEnd : degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2)
    (hOne : (offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card+1=2+l+(r-k))
    (hTip : degreeGateThird (degreeGateWordEnd z.1 z.2.1.1) z.2.2∈faceVerts z.2.2)
    (hFresh : degreeGateThird (degreeGateWordEnd z.1 z.2.1.1) z.2.2∉
      offNativePairFootprint z.1 z.2.1.1 z.2.1.2)
    (hShort : (l-k)+(r-k)<M) :
    offNativeSelectedMarkedSector N d l r k M G base ⟨z,hZ⟩=.returnShort := by

  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z hZ
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1=z.2.1.1 := congrArg Prod.fst J.addrLeft
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1=z.2.1.2 := congrArg Prod.fst J.addrRight
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hP,hObj⟩ := Finset.mem_image.mp hX
  obtain ⟨_,hNe,hType,hLeft,hRight,hCut⟩ := Finset.mem_filter.mp hP
  have heq : e=z.1 := congrArg Prod.fst hObj
  have hWL := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hVR := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  change m.1=z.2.1.1 at hWL
  change n.1=z.2.1.2 at hVR
  have hLengths : z.2.1.1.length=l ∧ z.2.1.2.length=r :=
    by rw [←hWL,←hVR]; exact ⟨hLeft,hRight⟩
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
    (degreeGateBirthParent J.u) (C.live J.t J.ht).1 (C.live J.u J.hu).1 k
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
  change offNativeExposureSector C hs J.t J.u J.ht J.hu J.third k M
    (offNativeNested C hs J.t J.u J.ht J.hu)=.returnShort
  rw [hNested]
  exact off_native_short_exposure_selected C hs J.t J.u J.ht J.hu J.third k M
    hShare hEq hNot hDef (by omega)

/-- Once the two fixed legal positive words have the required
paint count, every fresh tip in the actual incident row extends
them to the original native sector. -/
theorem off_thin_actual_complete_fresh_row_admit
    (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (e : Edge) (W V : DegreeGateWord) (x y : ℕ)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hWL : W.length=l) (hVL : V.length=r) (hdL : l<d) (hdR : r<d)
    (hkl : k≤l) (hkr : k≤r) (hShort : (l-k)+(r-k)<M)
    (hNe : W≠V) (hCut : ∀ i,DegreeGateSharedIndex W V i↔i<k)
    (hW : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none W)
    (hV : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none V)
    (hEW : degreeGateWordEnd e W=canonicalEdge x y)
    (hEV : degreeGateWordEnd e V=canonicalEdge x y)
    (hOne : (offNativePairFootprint e W V).card+1=2+l+(r-k)) :
    ∀ z∈offShortActualCompleteFreshTipRow (liveProposals (physicalCompleteOffers N) G) e W V x y,
      ∃ hZ : z∈degreeGateNativeMarkedSector N d l r k G,
        offNativeSelectedMarkedSector N d l r k M G base ⟨z,hZ⟩=.returnShort := by
  intro z hz
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hInc,hOut⟩ := Finset.mem_filter.mp hτ
  obtain ⟨hLive,hEdge⟩ := Finset.mem_filter.mp hInc
  let t := degreeGateThird (canonicalEdge x y) τ
  have hTip : t∈faceVerts τ := by
    unfold t degreeGateThird
    split_ifs <;> simp [faceVerts]
  obtain ⟨hOKW,hOKV⟩ := off_short_actual_fresh_tip_replacement T d e (canonicalEdge x y) W V τ
    hW hV (by omega) (by omega) hEW hEV hLive hEdge ⟨t,hTip,hOut⟩
  have hm := (degree_gate_direct_roster_spec T d e none W τ).mpr hOKW
  have hn := (degree_gate_direct_roster_spec T d e none V τ).mpr hOKV
  have hNative : (e,(W,V),τ)∈degreeGateNativeMarkedSector N d l r k G := by
    apply Finset.mem_biUnion.mpr
    refine ⟨e,he,Finset.mem_image.mpr ⟨((W,τ),(V,τ)),?_,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hn⟩,
      fun h=>hNe (congrArg Prod.fst h),rfl,hWL,hVL,hCut⟩
  exact ⟨hNative,off_thin_fresh_selector_from_replayed_object N d l r k M G base
      (e,(W,V),τ) hNative hkl hkr (hEW.trans hEV.symm) hOne
      (by rw [hEW]; exact hTip) (by rw [hEW]; exact hOut) hShort⟩

/-- A literal selected fresh atom reads back into its own complete
incident row, independent of the common-prefix length. -/
theorem off_thin_native_fresh_selected_mem_complete_row
    (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r k G)
    (hSel : offNativeSelectedMarkedSector N d l r k M G base ⟨z,hZ⟩=.returnShort) :
    let T := liveProposals (physicalCompleteOffers N) G
    let f := degreeGateWordEnd z.1 z.2.1.1
    z∈offShortActualCompleteFreshTipRow T z.1 z.2.1.1 z.2.1.2 f.1 f.2 := by
  intro T f

  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z hZ
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector
    offOriginalMarkedSector offNativeExposureSector at hSel
  dsimp only at hSel
  have hNot := (off_first_return_short_iff _ _ _ _ _ _ _).mp hSel |>.2.2.2.2.1
  have hFresh : J.third∉U.image C.φ := of_decide_eq_false hNot
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hP,hObj⟩ := Finset.mem_image.mp hX
  have heq : e=z.1 := congrArg Prod.fst hObj
  have hm : m∈degreeGateDirectRoster T d e none :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).1
  have hOK := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm
  have hmW : m.1=z.2.1.1 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hmT : m.2=z.2.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hObj
  rw [heq,hmW,hmT] at hOK
  have hLive : z.2.2∈T := hOK.2.2.1
  have hInc : f∈z.2.2.edges := hOK.2.2.2.2
  have hSorted : f.1≤f.2 := by
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hInc
    rcases hInc with h|h|h
    · rw [h]; exact z.2.2.ab.le
    · rw [h]; exact z.2.2.bc.le
    · rw [h]; exact (z.2.2.ab.trans z.2.2.bc).le
  have hEq : canonicalEdge f.1 f.2=f :=
    Prod.ext (min_eq_left hSorted) (max_eq_right hSorted)
  have hRoot : degreeGatePaintEdge C.φ (0,1)=z.1 := by
    have hSort : z.1.1≤z.1.2 := heq ▸
      (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact Prod.ext (min_eq_left hSort) (max_eq_right hSort)
  have hTyped : degreeGateTyped C T :=
    degree_gate_layers_typed (degreeGateCoverStart z.1.1 z.1.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hSupport := off_short_native_pair_painted_footprint C hs T hTyped J.t J.u J.ht J.hu
  dsimp only at hSupport
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1=z.2.1.1 := congrArg Prod.fst J.addrLeft
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1=z.2.1.2 := congrArg Prod.fst J.addrRight
  rw [hW,hV,hRoot] at hSupport
  change U.image C.φ=offNativePairFootprint z.1 z.2.1.1 z.2.1.2 at hSupport
  have hThird : J.third=degreeGateThird f z.2.2 := by
    change degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent J.t)) z.2.2=_
    rw [←degree_gate_address_current C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1,hRoot,hW]
  apply Finset.mem_map.mpr
  refine ⟨z.2.2,Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · exact Finset.mem_filter.mpr ⟨hLive,hEq.symm ▸ hInc⟩
  · rw [hEq,←hThird,←hSupport]
    exact hFresh


/-- Literal word fibre of the native bank. Use the returnShort
tag with classifier bound J+1 throughout the retained bank, then
apply the actual geometric rectangle independently. -/
def offThinNativeFreshWordFibre (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (e : Edge) (W V : DegreeGateWord) : Finset DegreeGateHostMarkedObject :=
  let A := degreeGateNativeMarkedSector N d l r k G
  (A.attach.filter (fun z=>
    z.val=(e,(W,V),z.val.2.2) ∧
      offNativeSelectedMarkedSector N d l r k M G base z=.returnShort)).map
    ⟨Subtype.val,Subtype.val_injective⟩

/-- Exact fresh row census at fixed original words. Both directions
preserve the offer type and hence the coefficient at every dial. -/
theorem off_thin_native_fresh_word_fibre_eq (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (e : Edge) (W V : DegreeGateWord)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hWL : W.length=l) (hVL : V.length=r) (hdL : l<d) (hdR : r<d)
    (hkl : k≤l) (hkr : k≤r) (hShort : (l-k)+(r-k)<M)
    (hNe : W≠V) (hCut : ∀ i,DegreeGateSharedIndex W V i↔i<k)
    (hW : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none W)
    (hV : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none V)
    (hEnd : degreeGateWordEnd e V=degreeGateWordEnd e W)
    (hOne : (offNativePairFootprint e W V).card+1=2+l+(r-k)) :
    let f := degreeGateWordEnd e W
    canonicalEdge f.1 f.2=f →
    offThinNativeFreshWordFibre N d l r k M G base e W V=
      offShortActualCompleteFreshTipRow (liveProposals (physicalCompleteOffers N) G) e W V f.1 f.2 := by
  intro f hf
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hWords,hSel⟩ := (Finset.mem_filter.mp hj).2
    have hRow := off_thin_native_fresh_selected_mem_complete_row N d l r k M G base
      j.val j.property hSel
    change j.val∈offShortActualCompleteFreshTipRow (liveProposals (physicalCompleteOffers N) G)
      j.val.1 j.val.2.1.1 j.val.2.1.2 (degreeGateWordEnd j.val.1 j.val.2.1.1).1
      (degreeGateWordEnd j.val.1 j.val.2.1.1).2 at hRow
    have hRoot : j.val.1=e := congrArg Prod.fst hWords
    have hLeft : j.val.2.1.1=W := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hWords
    have hRight : j.val.2.1.2=V := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hWords
    simp only [hRoot,hLeft,hRight] at hRow
    exact hRow
  · intro hz
    obtain ⟨hZ,hSel⟩ := off_thin_actual_complete_fresh_row_admit N d l r k M G base e W V f.1 f.2
      he hWL hVL hdL hdR hkl hkr hShort hNe hCut hW hV hf.symm (hEnd.trans hf.symm) hOne z hz
    obtain ⟨τ,_,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨⟨(e,(W,V),τ),hZ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,rfl,hSel⟩,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
