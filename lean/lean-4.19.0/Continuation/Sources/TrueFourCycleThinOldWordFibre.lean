module

public import TrueFourCycleThinPositiveOldRoster
public import TrueFourCycleThinOriginalSectorReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The literal enrolled tip may be an actual preceding type. Both
occurrence exclusions and the raw nonnesting test belong to the
physical old-tip row. -/
def offThinActualOldTipOffers (T : Finset Offer) (e : Edge)
    (W V : DegreeGateWord) (x y : ℕ) : Finset Offer :=
  (offFreshIncidentOffers T x y).filter fun τ=>
    degreeGateThird (canonicalEdge x y) τ∈offNativePairFootprint e W V ∧
      some τ≠degreeGateWordLast none W ∧ some τ≠degreeGateWordLast none V ∧
      offShortTrueNonnested τ W V

def offThinActualCompleteOldTipRow (T : Finset Offer) (e : Edge)
    (W V : DegreeGateWord) (x y : ℕ) : Finset DegreeGateHostMarkedObject :=
  (offThinActualOldTipOffers T e W V x y).map
    ⟨fun τ=>(e,(W,V),τ),fun _ _ h=>congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) h⟩

theorem off_thin_actual_old_tip_offers_card (T : Finset Offer) (e : Edge)
    (W V : DegreeGateWord) (x y : ℕ) :
    (offThinActualOldTipOffers T e W V x y).card≤(offNativePairFootprint e W V).card :=
  (Finset.card_le_card (show offThinActualOldTipOffers T e W V x y⊆
    (offFreshIncidentOffers T x y).filter
      (fun τ=>degreeGateThird (canonicalEdge x y) τ∈offNativePairFootprint e W V) by
    intro τ hτ
    obtain ⟨hR,hOld,_,_,_⟩ := (Finset.mem_filter.mp hτ)
    exact Finset.mem_filter.mpr ⟨hR,hOld⟩)).trans
    (off_native_equal_focus_old_tip_card T x y (offNativePairFootprint e W V))

/-- Exact converse to old-tip readback, using the ordered words and
their full raw painted label set. -/
theorem off_thin_old_selector_from_replayed_object
    (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r k G)
    (hEnd : degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2)
    (hOne : (offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card+1=2+l+(r-k))
    (hOld : degreeGateThird (degreeGateWordEnd z.1 z.2.1.1) z.2.2∈
      offNativePairFootprint z.1 z.2.1.1 z.2.1.2)
    (hNonnested : offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2) :
    offNativeSelectedMarkedSector N d l r k M G base ⟨z,hZ⟩=.returnOld := by

  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z hZ
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1 =
      z.2.1.1 := congrArg (fun p : DegreeGateWord×Offer=>p.1) J.addrLeft
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1 =
      z.2.1.2 := congrArg (fun p : DegreeGateWord×Offer=>p.1) J.addrRight
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hP,hObj⟩ := Finset.mem_image.mp hX
  obtain ⟨_,hNe,hType,hLeft,hRight,hCut⟩ := Finset.mem_filter.mp hP
  have heq : e=z.1 := congrArg Prod.fst hObj
  have hWL : m.1=z.2.1.1 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hVR : n.1=z.2.1.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  have hLengths : z.2.1.1.length=l ∧ z.2.1.2.length=r :=
    ⟨hWL ▸ hLeft,hVR ▸ hRight⟩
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
      off_short_old_actual_exposure_image C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1,
      hRoot,hW,hV,hEnd]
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
  have hIn : J.third∈U.image C.φ := by rw [hSupport,hThird]; exact hOld
  have hNested : offNativeNested C hs J.t J.u J.ht J.hu=false :=
    off_short_raw_nonnested_implies_typed C hs J.t J.u J.ht J.hu
      (by rw [J.addrLeft,J.addrRight]; exact hNonnested)
  unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector offOriginalMarkedSector
    offNativeExposureSector
  exact (off_second_return_old_iff _ _ _ _ _ _ _).mpr
    ⟨hNested,decide_eq_true hShare,decide_eq_true hEq,hDef,decide_eq_true hIn⟩

theorem off_thin_old_selected_mem_complete_row
    (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r k G)
    (hOld : offNativeSelectedMarkedSector N d l r k M G base ⟨z,hZ⟩=.returnOld) :
    let T := liveProposals (physicalCompleteOffers N) G
    let f := degreeGateWordEnd z.1 z.2.1.1
    z∈offThinActualCompleteOldTipRow T z.1 z.2.1.1 z.2.1.2 f.1 f.2 := by
  intro T f
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z hZ
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  obtain ⟨hNested,_,_,_,hTip⟩ := off_short_old_original_selector_fields N d l r k M G base
    ⟨z,hZ⟩ hOld
  have hNonnested := (off_thin_selected_lift_nonnested_iff J).mp hNested

  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hP,hObj⟩ := Finset.mem_image.mp hX
  have heq : e=z.1 := congrArg Prod.fst hObj
  have hm : m∈degreeGateDirectRoster T d e none :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).1
  have hOK := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm
  rw [heq,congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj,
    congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hObj] at hOK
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
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1 =
      z.2.1.1 := congrArg (fun p : DegreeGateWord×Offer=>p.1) J.addrLeft
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1 =
      z.2.1.2 := congrArg (fun p : DegreeGateWord×Offer=>p.1) J.addrRight
  rw [hW,hV,hRoot] at hSupport
  change U.image C.φ=offNativePairFootprint z.1 z.2.1.1 z.2.1.2 at hSupport
  have hThird : J.third=degreeGateThird f z.2.2 := by
    change degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent J.t)) z.2.2=_
    rw [←degree_gate_address_current C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1,hRoot,hW]
  have hOldLabel : degreeGateThird (canonicalEdge f.1 f.2) z.2.2∈
      offNativePairFootprint z.1 z.2.1.1 z.2.1.2 := by
    rw [hEq,←hThird,←hSupport]
    exact hTip
  obtain ⟨_,_,hSame,_,_,_⟩ := Finset.mem_filter.mp hP
  have hn : n∈degreeGateDirectRoster T d e none :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).2
  have hVR : n.1=z.2.1.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  have hMark : m.2=z.2.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hObj
  have hR := (degree_gate_direct_roster_spec T d e none n.1 n.2).mp hn
  rw [heq,hVR,←hSame,hMark] at hR
  exact Finset.mem_map.mpr ⟨z.2.2,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hLive,hEq.symm ▸ hInc⟩,hOldLabel,hOK.2.2.2.1,
      hR.2.2.2.1,hNonnested⟩,by cases z; rfl⟩

theorem off_thin_actual_complete_old_row_admit
    (N d l r k M : ℕ) (G : Graph) (base : Offer)
    (e : Edge) (W V : DegreeGateWord) (x y : ℕ)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hWL : W.length=l) (hVL : V.length=r) (hdL : l<d) (hdR : r<d)
    (hNe : W≠V) (hCut : ∀ i,DegreeGateSharedIndex W V i↔i<k)
    (hW : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none W)
    (hV : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none V)
    (hEW : degreeGateWordEnd e W=canonicalEdge x y)
    (hEV : degreeGateWordEnd e V=canonicalEdge x y)
    (hOne : (offNativePairFootprint e W V).card+1=2+l+(r-k)) :
    ∀ z∈offThinActualCompleteOldTipRow (liveProposals (physicalCompleteOffers N) G) e W V x y,
      ∃ hZ : z∈degreeGateNativeMarkedSector N d l r k G,
        offNativeSelectedMarkedSector N d l r k M G base ⟨z,hZ⟩=.returnOld := by
  intro z hz
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hInc,hOld,hPrevL,hPrevR,hNN⟩ := Finset.mem_filter.mp hτ
  obtain ⟨hLive,hEdge⟩ := Finset.mem_filter.mp hInc
  have hm := (degree_gate_direct_roster_spec T d e none W τ).mpr
    ⟨hW,hWL ▸ hdL,hLive,hPrevL,hEW.symm ▸ hEdge⟩
  have hn := (degree_gate_direct_roster_spec T d e none V τ).mpr
    ⟨hV,hVL ▸ hdR,hLive,hPrevR,hEV.symm ▸ hEdge⟩
  have hNative : (e,(W,V),τ)∈degreeGateNativeMarkedSector N d l r k G := by
    apply Finset.mem_biUnion.mpr
    refine ⟨e,he,Finset.mem_image.mpr ⟨((W,τ),(V,τ)),?_,rfl⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hm,hn⟩,fun h=>hNe (congrArg Prod.fst h),rfl,hWL,hVL,hCut⟩
  exact ⟨hNative,off_thin_old_selector_from_replayed_object N d l r k M G base
    (e,(W,V),τ) hNative (hEW.trans hEV.symm) hOne (by rw [hEW]; exact hOld) hNN⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
