module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The actual raw exit bit agrees with the first-exit orientation
of the decoded local arms. It is independent of any atlas choice. -/
theorem off_short_old_actual_raw_exit_bit
    (P : OffShortRawParts) (k : ℕ) (hP : P.earlier.length=k) :
    decide ((P.leftWord[k]?).map Prod.snd=(P.rightWord[k]?).map Prod.snd)=
      decide (P.leftStart=P.rightStart) := by
  subst k
  have hL : P.leftWord[P.earlier.length]?=some (P.terminal,P.leftStart) := by
    simp [OffShortRawParts.leftWord,List.append_assoc,List.getElem?_append_right]
  have hR : P.rightWord[P.earlier.length]?=some (P.terminal,P.rightStart) := by
    simp [OffShortRawParts.rightWord,List.append_assoc,List.getElem?_append_right]
  rw [hL,hR]
  simp

/-- True old-label carrier bound for one original marked object, on
its full physical footprint. The arm-local wheel labels have not
been used to truncate the set of possible old thirds. -/
theorem off_short_old_selected_actual_cap
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualOldSelected N d k a b L B G base shared) :
    (offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card≤offShortReleaseOldCap L N := by
  obtain ⟨hZ,_,ha,hb,hJ,_⟩ := off_short_old_actual_selected_mem
    N d k a b L B G base shared z hz
  let T := liveProposals (physicalCompleteOffers N) G
  let J := offNativeSelectedMarkLift N d (k+1+a) (k+1+b) (k+1) G base z hZ
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  have hTyped : degreeGateTyped C T :=
    degree_gate_layers_typed (degreeGateCoverStart z.1.1 z.1.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hUnique : degreeGateUniqueBirthTop C :=
    degree_gate_unique_top_layers T _ _ base d
  have hW := congrArg Prod.fst J.addrLeft
  have hV := congrArg Prod.fst J.addrRight
  change degreeGateResourceAddress C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1=z.2.1.1 at hW
  change degreeGateResourceAddress C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1=z.2.1.2 at hV
  have hRoot : degreeGatePaintEdge C.φ (0,1)=z.1 := by
    obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨_,_,hObj⟩ := Finset.mem_image.mp hX
    have heq : e=z.1 := congrArg Prod.fst hObj
    have hSort : z.1.1≤z.1.2 := heq ▸
      (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact Prod.ext (min_eq_left hSort) (max_eq_right hSort)
  have hLengths : z.2.1.1.length=k+1+a ∧ z.2.1.2.length=k+1+b ∧
      ∀ i,DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<k+1 := by
    obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨m,n⟩,hP,hObj⟩ := Finset.mem_image.mp hX
    obtain ⟨_,_,_,hL,hR,hCut⟩ := Finset.mem_filter.mp hP
    have hL' := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
    have hR' := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
    change m.1=z.2.1.1 at hL'
    change n.1=z.2.1.2 at hR'
    rw [←hL',←hR']
    exact ⟨hL,hR,hCut⟩
  have hSupport := off_short_native_pair_painted_footprint C hs T hTyped J.t J.u J.ht J.hu
  dsimp only at hSupport
  rw [hW,hV,hRoot] at hSupport
  have hCard := off_native_pair_formal_vertices_card C hs hUnique T hTyped
    (degreeGateBirthParent J.t) (degreeGateBirthParent J.u) (C.live J.t J.ht).1 (C.live J.u J.hu).1 (k+1)
  dsimp only at hCard
  rw [hW,hV] at hCard
  have hSize := hCard hLengths.2.2
  rw [hLengths.1,hLengths.2.1] at hSize
  rw [←hSupport]
  have hUp : ((offShortFormalPairSupport C hs J.t J.u J.ht J.hu).image C.φ).card≤
      (offShortFormalPairSupport C hs J.t J.u J.ht J.hu).card := Finset.card_image_le
  change (offShortFormalPairSupport C hs J.t J.u J.ht J.hu).card=_ at hSize
  refine hUp.trans ?_
  unfold offShortReleaseOldCap
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
