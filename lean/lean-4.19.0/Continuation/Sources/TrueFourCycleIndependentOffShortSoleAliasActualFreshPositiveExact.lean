module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshCompleteRowAdmit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Read exact raw positive geometry fields for the selected original
fresh atom; all fields are invariant when the fresh type is changed. -/
theorem off_short_actual_fresh_selected_positive_exact
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualFreshSelected N d k a b L B G base shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    let f := degreeGateWordEnd z.1 z.2.1.1
    degreeGateAllowedWord T z.1 none z.2.1.1 ∧
    degreeGateAllowedWord T z.1 none z.2.1.2 ∧
    canonicalEdge f.1 f.2=f ∧ degreeGateWordEnd z.1 z.2.1.2=f ∧
    z.2.1.1.length=k+1+a ∧ z.2.1.2.length=k+1+b ∧ z.2.1.1≠z.2.1.2 ∧
    (∀ i,DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<k+1) ∧
    (offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card+1=3+k+a+b ∧
    B≤k ∧ a≤L ∧ b≤L ∧ k+1+a+b≤offShortReleaseCutoff L N ∧
    decide ((z.2.1.1[k]?).map Prod.snd=(z.2.1.2[k]?).map Prod.snd)=shared ∧
    z.1∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) := by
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
  have hF := (off_first_return_short_iff _ _ _ _ _ _ _).mp hSel
  have hFullDef : U.card-(U.image C.φ).card=1 := hF.2.2.2.1
  have hExpose : (offExposeEndpoints (degreeGateBirthParent J.t)).image C.φ=
      (offExposeEndpoints (degreeGateBirthParent J.u)).image C.φ := of_decide_eq_true hF.2.2.1
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hP,hObj⟩ := Finset.mem_image.mp hX
  have heq : e=z.1 := congrArg Prod.fst hObj
  obtain ⟨hPair,hNe,hSame,hL,hR,hCut⟩ := Finset.mem_filter.mp hP
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hPair
  have hOK := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm
  have hOK' := (degree_gate_direct_roster_spec T d e none n.1 n.2).mp hn
  have hWL := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj
  have hWR := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj
  change m.1=z.2.1.1 at hWL
  change n.1=z.2.1.2 at hWR
  have hWL' : z.2.1.1.length=k+1+a := hWL ▸ hL
  have hWR' : z.2.1.2.length=k+1+b := hWR ▸ hR
  have hCut' (i : ℕ) : DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<k+1 := by
    simpa only [hWL,hWR] using hCut i
  have hNe' : z.2.1.1≠z.2.1.2 := fun h=>hNe (Prod.ext (hWL.trans (h.trans hWR.symm)) hSame)
  have hRawR : degreeGateAllowedWord T z.1 none z.2.1.2 := by
    simpa only [heq,hWR] using hOK'.1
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
  have hCard := off_native_pair_formal_vertices_card C hs
    (degree_gate_unique_top_layers T _ _ base d) T hTyped (degreeGateBirthParent J.t)
    (degreeGateBirthParent J.u) (C.live J.t J.ht).1 (C.live J.u J.hu).1 (k+1)
  dsimp only at hCard
  rw [hW,hV] at hCard
  have hSize := hCard hCut'
  rw [hWL',hWR'] at hSize
  change U.card=_ at hSize
  rw [hSupport] at hFullDef
  have hBorn :
      degreeGatePaintEdge C.φ (degreeGateBirthParent J.t)=f := by
    rw [←degree_gate_address_current C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1,hRoot,hW]
  have hBorn' :
      degreeGatePaintEdge C.φ (degreeGateBirthParent J.u)=degreeGateWordEnd z.1 z.2.1.2 := by
    rw [←degree_gate_address_current C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1,hRoot,hV]
  have hEndpoints :
      offExposeEndpoints f=offExposeEndpoints (degreeGateWordEnd z.1 z.2.1.2) := by
    rw [off_short_old_actual_exposure_image C hs (degreeGateBirthParent J.t) (C.live J.t J.ht).1,
      off_short_old_actual_exposure_image C hs (degreeGateBirthParent J.u) (C.live J.u J.hu).1,
      hRoot,hW,hV] at hExpose
    exact hExpose
  have hPhysical : degreeGateWordEnd z.1 z.2.1.2=f := by
    let g := degreeGateWordEnd z.1 z.2.1.2
    have hg : g.1≤g.2 := by
      unfold g
      rw [←hBorn']
      exact min_le_max
    have hg₁ : g.1∈offExposeEndpoints f := hEndpoints.symm ▸ (by simp [g,offExposeEndpoints])
    have hg₂ : g.2∈offExposeEndpoints f := hEndpoints.symm ▸ (by simp [g,offExposeEndpoints])
    have hf₁ : f.1∈offExposeEndpoints g := hEndpoints ▸ (by simp [offExposeEndpoints])
    have hf₂ : f.2∈offExposeEndpoints g := hEndpoints ▸ (by simp [offExposeEndpoints])
    have h₁ : g.1=f.1 := by
      simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hg₁ hf₁
      rcases hg₁ with h|h
      · exact h
      · rcases hf₁ with t|t <;> omega
    have h₂ : g.2=f.2 := by
      simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hg₂ hf₂
      rcases hg₂ with h|h
      · rcases hf₂ with t|t <;> omega
      · exact h
    exact Prod.ext h₁ h₂
  obtain ⟨hl,ha,hb,hJ,_,hBit⟩ := (Finset.mem_filter.mp hw).2
  exact ⟨hOK.1,hRawR,hEq,hPhysical,hWL',hWR',hNe',hCut',by change (offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card+1=3+k+a+b; omega,hl,ha,hb,hJ,hBit,heq ▸ he⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
