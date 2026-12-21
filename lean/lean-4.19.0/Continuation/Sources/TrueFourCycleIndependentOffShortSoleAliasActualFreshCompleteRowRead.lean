module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshCompleteRowAdmit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Every actually fresh-selected original entry belongs to the
complete incident row of its own literal exposed end. No choice of
unoriented root or artificial mark is involved in this direction. -/
theorem off_short_actual_fresh_selected_mem_complete_row
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualFreshSelected N d k a b L B G base shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    let f := degreeGateWordEnd z.1 z.2.1.1
    z∈offShortActualCompleteFreshTipRow T z.1 z.2.1.1 z.2.1.2 f.1 f.2 := by
  intro T f
  obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hz
  change w.val=z at he
  subst z
  let z := w.val
  have hZ := w.property
  have hSel := (Finset.mem_filter.mp hw).2.2.2.2.2.1
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d (k+1+a) (k+1+b) (k+1) G base z hZ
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

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
