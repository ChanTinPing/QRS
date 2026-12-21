module

public import TrueFourCycleIndependentOffShortActualCleanBackChainOriginalEntry
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Exact local positive support cardinal provides a cap on its
painted footprint before assuming it is injective. -/
theorem off_short_local_port_physical_card_cap
    (N d a b : ℕ) (G : Graph) (base : Offer)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :
    (offNativePairFootprint p.val.1 p.val.2.1.1 p.val.2.1.2).card ≤
      2+p.val.2.1.1.length+(p.val.2.1.2.length-1) := by
  let z := p.val
  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let M := offNativeSelectedMarkLift N d (a+1) (b+1) 1 G base z p.property
  have hTyped : degreeGateTyped C T :=
    degree_gate_layers_typed _ T (by simp [degreeGateTyped,degreeGateCoverStart]) d
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp p.property
  obtain ⟨⟨u,v⟩,hM,hz⟩ := Finset.mem_image.mp hx
  have hRoot : e=z.1 := congrArg Prod.fst hz
  have hW : u.1=z.2.1.1 := congrArg (fun x : DegreeGateHostMarkedObject=>x.2.1.1) hz
  have hV : v.1=z.2.1.2 := congrArg (fun x : DegreeGateHostMarkedObject=>x.2.1.2) hz
  have hCut := (Finset.mem_filter.mp hM).2.2.2.2.2
  have hCut' : ∀ j,DegreeGateSharedIndex z.2.1.1 z.2.1.2 j↔j<1 := by
    simpa only [hW,hV] using hCut
  have hOrder : z.1.1≤z.1.2 := hRoot ▸
    (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
  have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
    (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
  have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
    (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
  have hPaint : degreeGatePaintEdge C.φ (0,1)=z.1 := by
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact Prod.ext (min_eq_left hOrder) (max_eq_right hOrder)
  have hCW : degreeGateResourceAddress C hs (degreeGateBirthParent M.t) (C.live M.t M.ht).1 = z.2.1.1 :=
    congrArg Prod.fst M.addrLeft
  have hCV : degreeGateResourceAddress C hs (degreeGateBirthParent M.u) (C.live M.u M.hu).1 = z.2.1.2 :=
    congrArg Prod.fst M.addrRight
  have hCard := off_native_pair_formal_vertices_card C hs
    (degree_gate_unique_top_layers T z.1.1 z.1.2 base d) T hTyped
    (degreeGateBirthParent M.t) (degreeGateBirthParent M.u)
    (C.live M.t M.ht).1 (C.live M.u M.hu).1 1
  have hp := off_short_native_pair_painted_footprint C hs T hTyped M.t M.u M.ht M.hu
  dsimp only at hCard hp
  rw [hCW,hCV] at hCard
  rw [hCW,hCV,hPaint] at hp
  rw [←hp,←hCard hCut']
  exact Finset.card_image_le

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy