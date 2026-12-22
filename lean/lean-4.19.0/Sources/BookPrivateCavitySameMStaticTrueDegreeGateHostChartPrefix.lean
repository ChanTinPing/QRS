module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartLabels
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_chart_word_length (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e : Edge) (he : e∈C.graph) :
    (degreeGateResourceAddress C hs e he).length=(degreeGateAncestralBirths C hs e he).length := by
  have h := congrArg List.length (degree_gate_address_oriented_birth_labels C hs T hT e he)
  simpa using h

theorem degree_gate_chart_word_take_resource (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e : Edge) (he : e∈C.graph) (j : ℕ) (hj : j≤(degreeGateResourceAddress C hs e he).length) :
    ∃ f : Edge,∃ hf : f∈C.graph,
      degreeGateResourceAddress C hs f hf=(degreeGateResourceAddress C hs e he).take j ∧
      degreeGateAncestralBirths C hs f hf=(degreeGateAncestralBirths C hs e he).take j := by
  generalize hTop : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    have hLen (e : Edge) (he : e∈C.graph) :
        (degreeGateResourceAddress C hs e he).length=(degreeGateAncestralBirths C hs e he).length :=
      degree_gate_chart_word_length C hs (C.roster.image C.physical) (fun t ht=>mem_image_of_mem _ ht) e he
    by_cases hfull : j=(degreeGateResourceAddress C hs e he).length
    · refine ⟨e,he,?_,?_⟩
      · rw [hfull,List.take_length]
      · rw [hfull,hLen,List.take_length]
    · by_cases hR : e=(0,1)
      · subst e
        rw [degree_gate_resource_address_root] at hj hfull
        simp at hj hfull
        exact False.elim (hfull hj)
      · let t := degreeGateBirthOf hs e he hR
        obtain ⟨ht,hChild⟩ := degree_gate_birth_of_spec hs e he hR
        change t∈C.roster at ht
        change degreeGateBirthChild t e at hChild
        let p := degreeGateBirthParent t
        have hp := degree_gate_tree_parent_decreases C e t ht hChild
        have hAddr := degree_gate_birth_address_of_known C hs t ht e he hChild
        have hA : degreeGateAncestralBirths C hs e he = degreeGateAncestralBirths C hs p hp.1 ++ [t] := by
          rw [degreeGateAncestralBirths,dite_eq_right hR]
        have hPrior : j≤(degreeGateResourceAddress C hs p hp.1).length := by
          rw [hAddr,List.length_append,List.length_singleton] at hj hfull
          exact Nat.le_of_lt_succ (lt_of_le_of_ne hj hfull)
        obtain ⟨f,hf,hF,hB⟩ := ih p.2 (hp.2.trans_le hTop.le) p hp.1 hPrior rfl
        refine ⟨f,hf,?_,?_⟩
        · rw [hAddr,List.take_append_of_le_length hPrior]
          exact hF
        · rw [hA,List.take_append_of_le_length (by rwa [←hLen])]
          exact hB

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
