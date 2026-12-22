module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartSharedAt
public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_chart_spoke_at (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e : Edge) (he : e∈C.graph)
    (i : Fin (degreeGateAncestralBirths C hs e he).length) :
    let q := (degreeGateAncestralBirths C hs e he)[i.val]
    let z := (degreeGateRealWordTrace (C.φ 0,C.φ 1) (degreeGateResourceAddress C hs e he))[i.val]?.getD ((0,0),0)
    z.2=C.φ q.c ∧
      ({canonicalEdge z.1.1 z.2,canonicalEdge z.1.2 z.2}:Finset Edge)
        =(degreeGateSpokes q).image (degreeGatePaintEdge C.φ) := by
  intro q z
  let W := degreeGateResourceAddress C hs e he
  let root := (C.φ 0,C.φ 1)
  have hWL : W.length=(degreeGateAncestralBirths C hs e he).length :=
    degree_gate_chart_word_length C hs T hT e he
  have hi : i.val<W.length := hWL.symm ▸ i.isLt
  have hIndex := degree_gate_chart_ancestor_index C hs e he i
  have hQR : q∈C.roster :=
    (degree_gate_ancestral_births_geom C hs e he).1 (List.mem_toFinset.mpr (List.getElem_mem i.isLt))
  change degreeGateCandidateCode C hs q=degreeGateAncestorAt W ⟨i.val,hi⟩ at hIndex
  unfold degreeGateCandidateCode degreeGateAncestorAt at hIndex
  rw [dite_eq_left hQR] at hIndex
  have hPref : degreeGateResourceAddress C hs (degreeGateBirthParent q) (C.live q hQR).1 = W.take i.val :=
    congrArg Prod.fst hIndex
  have hType : C.physical q=W[i.val].1 := congrArg Prod.snd hIndex
  have hAllowed := degree_gate_address_allowed C hs T hT (degreeGateBirthParent q) (C.live q hQR).1
  have hE := degree_gate_oriented_end_sound T root none _ hAllowed
  change _ = degreeGateWordEnd (degreeGatePaintEdge C.φ (0,1))
      (degreeGateResourceAddress C hs (degreeGateBirthParent q) (C.live q hQR).1) at hE
  erw [degree_gate_address_current,hPref] at hE
  let F := degreeGateOrientedEnd root (W.take i.val)
  have hZ : z=(F,C.φ q.c) := by
    change ((degreeGateOrientedTrace root (degreeGateOrientedWords root W))[i.val]?).getD _ = _
    rw [degree_gate_oriented_trace_word_at root W ⟨i.val,hi⟩]
    change (some (F,degreeGateThird (degreeGateOrderedState F) W[i.val].1)).getD _=_
    rw [←hType,hE,degree_gate_painted_birth_third C q hQR]
    rfl
  rw [hZ]
  refine ⟨rfl,?_⟩
  change canonicalEdge F.1 F.2=canonicalEdge (C.φ q.a) (C.φ q.b) at hE
  rcases degree_gate_canonical_pair_cases _ _ _ _ hE with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    simp [degreeGateSpokes,degreeGatePaintEdge,h₁,h₂,Finset.pair_comm]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
