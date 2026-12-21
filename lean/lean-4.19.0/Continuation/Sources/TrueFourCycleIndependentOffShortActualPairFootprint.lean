module

public import TrueFourCycleIndependentOffShortPairFootprintGraft
public import TrueFourCycleIndependentOffFreshBothArmsPaintedSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

/-- The painted support is exactly the union read from actual words. -/
theorem off_short_native_pair_painted_footprint
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (hT : degreeGateTyped C T)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let W := degreeGateResourceAddress C hs e (C.live t ht).1
    let V := degreeGateResourceAddress C hs f (C.live u hu).1
    let L := degreeGateAncestralBirths C hs e (C.live t ht).1
    let R := degreeGateAncestralBirths C hs f (C.live u hu).1
    let X := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
    X.image C.φ=offNativePairFootprint (degreeGatePaintEdge C.φ (0,1)) W V := by
  intro e f W V L R X
  let o := (C.φ 0,C.φ 1)
  let p := degreeGatePaintEdge C.φ (0,1)
  let EW : Finset ℕ := {o.1,o.2}
  let B := ((degreeGatePhysicalWordLabels p W).map Prod.fst).toFinset
  let D := ((degreeGatePhysicalWordLabels p V).map Prod.fst).toFinset
  have hP : degreeGateOrderedState o=p := rfl
  have hW := degree_gate_address_allowed C hs T hT e (C.live t ht).1
  have hV := degree_gate_address_allowed C hs T hT f (C.live u hu).1
  have hRW := off_fresh_oriented_tops_eq_edge_tops T W o none (hP.symm ▸ hW)
  have hRV := off_fresh_oriented_tops_eq_edge_tops T V o none (hP.symm ▸ hV)
  have hX := off_fresh_both_arms_painted_enrolled_support C hs T hT t u ht hu
  change X.image C.φ=insert o.1 (insert o.2
    (((degreeGateOrientedWords o W).map Prod.fst).toFinset ∪
     ((degreeGateOrientedWords o V).map Prod.fst).toFinset)) at hX
  rw [hRW,hRV,hP] at hX
  have hEW : EW=({p.1,p.2}:Finset ℕ) := by
    change ({o.1,o.2} : Finset ℕ) = {min o.1 o.2, max o.1 o.2}
    rcases le_total o.1 o.2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · ext x
      simp only [min_eq_right h, max_eq_left h, Finset.mem_insert, Finset.mem_singleton, or_comm]
  have h1 : EW∪B=EW∪offRawFaceVerts W := by
    rw [hEW]
    exact off_native_raw_forward_face_footprint T W p none hW
  have h2 : EW∪D=EW∪offRawFaceVerts V := by
    rw [hEW]
    exact off_native_raw_forward_face_footprint T V p none hV
  calc
    _ = (EW∪B)∪(EW∪D) := by
      rw [hX]
      ext x
      simp only [EW,B,D,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    _ = _ := by
      rw [h1,h2,hEW]
      ext x
      simp only [offNativePairFootprint,Finset.mem_union]
      tauto

end
end JSP960.TrueFourCycle
