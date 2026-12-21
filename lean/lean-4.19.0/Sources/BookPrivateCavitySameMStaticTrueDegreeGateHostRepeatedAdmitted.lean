module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLiveBirthOptions
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateCountPrefix {N s : ℕ} (I : DegreeGatePlanLabels N s) : List ℕ :=
  (List.range' 2 s).map (degreeAuxFill I)

def degreeGateCountRoot {N s : ℕ} (I : DegreeGatePlanLabels N s) : ℕ×ℕ :=
  degreeGatePairMap (degreeAuxFill I) (0,1)

def degreeGateCountReplayParent {N s : ℕ} (P₀ : ℕ → Option (ℕ×Bool))
    (I : DegreeGatePlanLabels N s) (W : List ℕ) : ℕ×ℕ :=
  let e := degreeGateCountRoot I
  degreeGateHostPlanParent e P₀ (degreeGateHostPlanReplay e P₀ W)

theorem degree_gate_actual_inventory_contains_replayed_paid
    (N s : ℕ) (A : Finset Offer) (G : Graph) (P₀ : ℕ → Option (ℕ×Bool)) (root : ℕ×ℕ)
    (J : List ((ℕ×ℕ)×ℕ)) (U : Finset ℕ) (label : ℕ) (t : Offer)
    (ends : DegreeGatePlanLabels N s → List ℕ → Edge×Edge)
    (hPaid : DegreeGateActualPaidResult N s P₀ G
      U J root label)
    (hReplay : degreeGateHostPlanReplay root P₀ (J.map Prod.snd)=J)
    (hBirth : ∀ z ∈ J, z.2∈degreeGateHostBirthOptions (liveProposals A G) z.1.1 z.1.2)
    (ht : t∈liveProposals A G)
    (hEnds : ∀ I : DegreeGatePlanLabels N s, degreeGateCountRoot I=root →
      let E := ends I (J.map Prod.snd)
      canonicalEdge E.1.1 E.1.2∈t.edges ∧ canonicalEdge E.2.1 E.2.2∈t.edges) :
    ∃ x : Edge, ∃ I : DegreeGatePlanLabels N s,
      x.1<x.2 ∧ x.2<s+2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) ∧ degreeGateCountRoot I=root ∧
      (I,J.map Prod.snd,t)∈degreeGateHostActualRepeatedInventory N s A
        (degreeGateHostRepeatedTail (J.length-s-1)) P₀ x
        (degreeGateCountReplayParent P₀) degreeGateCountPrefix ends G := by
  obtain ⟨x,I,hx,hxN,hX,hMem,_,hPr,hRt,z,hz,_,hZ⟩ := hPaid
  have hSL := (List.getElem?_eq_some_iff.mp hz).choose
  have hz' : J[s]=z := (List.getElem?_eq_some_iff.mp hz).choose_spec
  have hOld : J[s].2∈(univ : Finset (Fin (s+2))).image (fun i=>(I i).val) := hz'.symm ▸ hZ
  have hCom := degree_gate_host_replayed_completion (liveProposals A G) P₀ root J s
    ((univ : Finset (Fin (s+2))).image (fun i=>(I i).val)) hSL hReplay hBirth hOld
  have hS : degreeGateCountPrefix I = (J.map Prod.snd).take s := by
    rw [←List.map_take]
    exact hPr
  have hR : degreeGateCountRoot I=root := hRt
  refine ⟨x,I,hx,hxN,hX,hR,?_⟩
  apply mem_biUnion.mpr
  refine ⟨I,hMem,?_⟩
  apply mem_biUnion.mpr
  refine ⟨J.map Prod.snd,?_,?_⟩
  · have hParent : degreeGateCountReplayParent P₀ I =
        (fun L => degreeGateHostPlanParent root P₀ (degreeGateHostPlanReplay root P₀ L)) := by
      funext L
      exact congrArg (fun root => degreeGateHostPlanParent root P₀ (degreeGateHostPlanReplay root P₀ L)) hR
    simpa only [hParent,hS] using hCom
  · exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hEnds I hR⟩,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
