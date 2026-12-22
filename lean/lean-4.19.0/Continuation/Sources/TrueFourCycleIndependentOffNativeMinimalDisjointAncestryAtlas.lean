module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraPacket
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Equality of the actual address and its final birth letter
recovers the formal birth, allowing us to split not only raw words
but their literal positive-birth lists. -/
theorem off_native_actual_known_child_ancestry
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (q : Offer) (hq : q∈C.roster) (e : Edge) (he : e∈C.graph)
    (hc : degreeGateBirthChild q e) :
    degreeGateAncestralBirths C hs e he =
      degreeGateAncestralBirths C hs (degreeGateBirthParent q) (C.live q hq).1 ++ [q] := by
  have hNot : e≠(0,1) := by
    intro h
    have ht := degree_gate_child_top q e hc
    rw [h] at ht
    have ha := q.ab
    have hb := q.bc
    change 1=q.c at ht
    omega
  let q' := degreeGateBirthOf hs e he hNot
  obtain ⟨hq',hc'⟩ := degree_gate_birth_of_spec hs e he hNot
  change q'∈C.roster at hq'
  change degreeGateBirthChild q' e at hc'
  have hA := degree_gate_birth_address_of_known C hs q hq e he hc
  have hB := degree_gate_birth_address_of_known C hs q' hq' e he hc'
  have hC := hA.symm.trans hB
  have hL : (C.physical q,degreeGatePaintEdge C.φ e)=(C.physical q',degreeGatePaintEdge C.φ e) := by
    simpa using congrArg List.getLast? hC
  rw [←hL] at hC
  have hId : degreeGateOfferAddress C hs q hq=degreeGateOfferAddress C hs q' hq' :=
    Prod.ext (List.append_cancel_right hC) (congrArg Prod.fst hL)
  have hQ := degree_gate_offer_address_injective C hs q q' hq hq' hId
  rw [degreeGateAncestralBirths,dite_eq_right hNot]
  change degreeGateAncestralBirths C hs (degreeGateBirthParent q') (C.live q' hq').1++[q']=_
  subst q
  rfl

theorem off_native_actual_atlas_ancestry_append
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s e : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (hs₀ : s∈C.graph) (he : e∈C.graph) :
    degreeGateAncestralBirths C hs e he=degreeGateAncestralBirths C hs s hs₀++W.map Prod.fst := by
  induction hW with
  | empty => simp
  | step hm hc hV ih =>
    rename_i m t e V
    have ht : t∈C.graph := by
      rcases hc with hc|hc
      · exact hc.symm ▸ (C.live m hm).2.2
      · exact hc.symm ▸ (C.live m hm).2.1
    rw [ih ht he,off_native_actual_known_child_ancestry C hs m hm t ht hc]
    simp [List.append_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
