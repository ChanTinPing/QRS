module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraChartImage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- True original marked pairs: nonnested, formally disjoint
exposing resources with the appropriate nonminimal alias threshold. The selector uses the canonical native chart. -/
def offNativeMinimalTwoExtraActualRoster (equal : Bool) (N d l r k : ℕ) (G : Graph) (base : Offer) :=
  let A := degreeGateNativeMarkedSector N d l r k G
  let T := liveProposals (physicalCompleteOffers N) G
  (A.attach.filter fun z =>
    let C := degreeGateLayers T (degreeGateCoverStart z.val.1.1 z.val.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.val.1.1 z.val.1.2 base) d
    let J := offNativeSelectedMarkLift N d l r k G base z.val z.property
    let X := (degreeGateAncestralBirths C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1).toFinset∪
      (degreeGateAncestralBirths C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1).toFinset
    let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
    offShortTrueNonnested z.val.2.2 z.val.2.1.1 z.val.2.1.2 ∧
    (¬∃ x,x∈offExposeEndpoints (degreeGateBirthParent J.t) ∧
         x∈offExposeEndpoints (degreeGateBirthParent J.u)) ∧
    (if equal then degreeGateWordEnd z.val.1 z.val.2.1.1=degreeGateWordEnd z.val.1 z.val.2.1.2
      else degreeGateWordEnd z.val.1 z.val.2.1.1≠degreeGateWordEnd z.val.1 z.val.2.1.2) ∧
    U.card-(U.image C.φ).card=offNativeMinimalRepeatQuota equal ∧
    (∃ q,OffNativeLiteralFirstRepeat C X q ∧ OffNativeLiteralTwoExtra C X q)).map ⟨Subtype.val,Subtype.val_injective⟩

theorem off_native_minimal_two_extra_actual_roster_subset (equal : Bool) (N d l r k : ℕ) (G : Graph) (base : Offer) :
    offNativeMinimalTwoExtraActualRoster equal N d l r k G base⊆degreeGateNativeMarkedSector N d l r k G := by
  intro z hz
  obtain ⟨w,_,rfl⟩ := mem_map.mp hz
  exact w.property

theorem off_native_minimal_two_extra_actual_paid_subset (equal : Bool) (N d Dmax l r k : ℕ) (G : Graph) (base : Offer)
    (hDepth : l+r≤Dmax) :
    offNativeMinimalTwoExtraActualRoster equal N d l r k G base⊆
      offNativeMinimalTwoExtraPaidImage equal N Dmax (physicalCompleteOffers N) G l r k := by
  intro z hz
  obtain ⟨w,hw,hr⟩ := mem_map.mp hz
  change w.val=z at hr
  subst z
  let A := physicalCompleteOffers N
  let T := liveProposals A G
  let C := degreeGateLayers T (degreeGateCoverStart w.val.1.1 w.val.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start w.val.1.1 w.val.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base w.val w.property
  obtain ⟨_,_,hEnds,hDefEq,hTwo⟩ := (Finset.mem_filter.mp hw).2
  obtain ⟨e,he,hX⟩ := mem_biUnion.mp w.property
  obtain ⟨⟨m,n⟩,hmn,hObj⟩ := mem_image.mp hX
  obtain ⟨_,hNe,hType,hL,hR,hCut⟩ := mem_filter.mp hmn
  have hRootE : e=w.val.1 := congrArg Prod.fst hObj
  have hRawL : m.1=w.val.2.1.1 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hRawR : n.1=w.val.2.1.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  have hRG : w.val.1∈G := hRootE ▸ (mem_filter.mp he).2
  have hN := physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)
  rw [hRootE] at hN
  have hφ0 : C.φ 0=w.val.1.1 :=
    (degree_gate_layers_extends (degreeGateCoverStart w.val.1.1 w.val.1.2 base) T
      (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
  have hφ1 : C.φ 1=w.val.1.2 :=
    (degree_gate_layers_extends (degreeGateCoverStart w.val.1.1 w.val.1.2 base) T
      (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
  have hCanonical : canonicalEdge w.val.1.1 w.val.1.2=w.val.1 :=
    Prod.ext (min_eq_left hN.1.le) (max_eq_right hN.1.le)
  have hOrdered : degreeGateOrderedState w.val.1=w.val.1 := hCanonical
  have hT : degreeGateTyped C T := degree_gate_layers_typed
    (degreeGateCoverStart w.val.1.1 w.val.1.2 base) T (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1 =
      w.val.2.1.1 := congrArg Prod.fst J.addrLeft
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1 =
      w.val.2.1.2 := congrArg Prod.fst J.addrRight
  have hτL : C.physical J.t=w.val.2.2 := congrArg Prod.snd J.addrLeft
  have hτR : C.physical J.u=w.val.2.2 := congrArg Prod.snd J.addrRight
  have hDistinct : J.t≠J.u := by
    intro h
    have hSame (a b : Offer) (ha : a∈C.roster) (hb : b∈C.roster) (hab : a=b) :
        degreeGateOfferAddress C hs a ha = degreeGateOfferAddress C hs b hb := by
      subst b
      rfl
    have hAddr := congrArg Prod.fst (hSame _ _ J.ht J.hu h)
    exact hNe (Prod.ext (hRawL.trans (hW.symm.trans (hAddr.trans (hV.trans hRawR.symm)))) hType)
  let X := (degreeGateAncestralBirths C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1).toFinset∪
    (degreeGateAncestralBirths C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1).toFinset
  have hGeo := degree_gate_two_mark_positive_ancestry C hs J.t J.u J.ht J.hu
  have hBounds : ∀ b∈degreeGateEdgeVertices (degreeGatePositiveSupport X),C.φ b<N := by
    rw [degree_gate_ancestral_vertices_eq X hGeo.2.1]
    intro b hb
    simp only [Finset.mem_insert] at hb
    rcases hb with rfl|rfl|hb
    · exact hφ0.symm ▸ hN.1.trans hN.2
    · exact hφ1.symm ▸ hN.2
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
      exact degree_gate_cover_chart_birth_label_bound N T C hT (filter_subset _ _) t (hGeo.1 ht)
  have hL' : w.val.2.1.1.length=l := hRawL ▸ hL
  have hR' : w.val.2.1.2.length=r := hRawR ▸ hR
  have hDef : offNativeMinimalRepeatQuota equal ≤
      (degreeGateEdgeVertices (degreeGatePositiveSupport X)).card-
      ((degreeGateEdgeVertices (degreeGatePositiveSupport X)).image C.φ).card := by
    rw [show (degreeGateEdgeVertices (degreeGatePositiveSupport X)).card-
      ((degreeGateEdgeVertices (degreeGatePositiveSupport X)).image C.φ).card=offNativeMinimalRepeatQuota equal from hDefEq]
  have hInj : ¬Set.InjOn C.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)) := by
    intro h
    have hCard := Finset.card_image_of_injOn h
    change offNativeMinimalRepeatQuota equal≤(degreeGateEdgeVertices (degreeGatePositiveSupport X)).card-
      ((degreeGateEdgeVertices (degreeGatePositiveSupport X)).image C.φ).card at hDef
    have hPos : 0<offNativeMinimalRepeatQuota equal := by cases equal <;> decide
    omega
  have hUnequal : equal=false → degreeGateWordEnd (degreeGateOrderedState (C.φ 0,C.φ 1))
      (degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1) ≠
      degreeGateWordEnd (degreeGateOrderedState (C.φ 0,C.φ 1))
      (degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1) := by
    intro he
    rw [he] at hEnds
    rw [hW,hV,hφ0,hφ1,Prod.eta,hOrdered]
    exact hEnds
  have H := off_native_minimal_two_extra_actual_chart_paid_mem equal N Dmax A G C hs
    (degree_gate_unique_top_layers T w.val.1.1 w.val.1.2 base d)
    (degree_gate_triangles_layers T _ (degree_gate_triangles_start _ _ _) d) hT
    (by rw [hφ0,hφ1]; exact hN.1.ne)
    (by simpa only [degreeGatePaintEdge,Prod.fst,Prod.snd,hφ0,hφ1,hCanonical] using hRG)
    J.t J.u J.ht J.hu hDistinct (hτL.trans hτR.symm) hBounds k
    (by rw [hW,hV,←hRawL,←hRawR]; exact hCut)
    hInj hUnequal hDef (by simpa only [degreeGateOfferAddress,hW,hV,hL',hR'] using hDepth) hTwo
  simpa only [degreeGateOfferAddress,hW,hV,hφ0,hφ1,Prod.eta,hτL,hL',hR'] using H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
