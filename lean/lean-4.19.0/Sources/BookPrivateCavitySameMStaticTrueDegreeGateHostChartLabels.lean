module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartThird
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTraceNext
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_address_oriented_birth_labels (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e : Edge) (he : e∈C.graph) :
    let B := degreeGateOrientedWords (C.φ 0,C.φ 1) (degreeGateResourceAddress C hs e he)
    B.map Prod.fst = (degreeGateAncestralBirths C hs e he).map fun t => C.φ t.c := by
  intro B
  generalize hTop : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hR : e=(0,1)
    · subst e
      simp [B,degree_gate_resource_address_root,degreeGateOrientedWords,degreeGateAncestralBirths]
    · let t := degreeGateBirthOf hs e he hR
      obtain ⟨ht,hChild⟩ := degree_gate_birth_of_spec hs e he hR
      change t∈C.roster at ht
      change degreeGateBirthChild t e at hChild
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases C e t ht hChild
      have hPrev := ih p.2 (hp.2.trans_le hTop.le) p hp.1 rfl
      have hAddr := degree_gate_birth_address_of_known C hs t ht e he hChild
      have hL := degree_gate_address_allowed C hs T hT p hp.1
      have hF := degree_gate_oriented_end_sound T (C.φ 0,C.φ 1) none _ hL
      change _ = degreeGateWordEnd (degreeGatePaintEdge C.φ (0,1)) (degreeGateResourceAddress C hs p hp.1) at hF
      rw [degree_gate_address_current] at hF
      change (degreeGateOrientedWords (C.φ 0,C.φ 1) (degreeGateResourceAddress C hs e he)).map Prod.fst=_
      rw [hAddr,degree_gate_oriented_words_append,List.map_append,hPrev]
      have hA : degreeGateAncestralBirths C hs e he = degreeGateAncestralBirths C hs p hp.1 ++ [t] := by
        rw [degreeGateAncestralBirths,dite_eq_right hR]
      rw [hA,List.map_append]
      congr 1
      change [degreeGateThird (degreeGateOrderedState (degreeGateOrientedEnd (C.φ 0,C.φ 1)
        (degreeGateResourceAddress C hs p hp.1))) (C.physical t)] = [C.φ t.c]
      rw [hF]
      exact congrArg (fun v : ℕ=>[v]) (degree_gate_painted_birth_third C t ht)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
