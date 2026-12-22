module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_chart_ancestor_index (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e : Edge) (he : e∈C.graph) (i : Fin (degreeGateAncestralBirths C hs e he).length) :
    degreeGateCandidateCode C hs (degreeGateAncestralBirths C hs e he)[i.val] =
      degreeGateAncestorAt (degreeGateResourceAddress C hs e he) ⟨i.val,by
        rw [degree_gate_chart_word_length C hs (C.roster.image C.physical) (fun t ht=>mem_image_of_mem _ ht)]
        exact i.isLt⟩ := by
  generalize hTop : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hR : e=(0,1)
    · subst e
      have H := i.isLt
      simp [degreeGateAncestralBirths] at H
    · let t := degreeGateBirthOf hs e he hR
      obtain ⟨ht,hChild⟩ := degree_gate_birth_of_spec hs e he hR
      change t∈C.roster at ht
      change degreeGateBirthChild t e at hChild
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases C e t ht hChild
      let B := degreeGateAncestralBirths C hs p hp.1
      let W := degreeGateResourceAddress C hs p hp.1
      have hA : degreeGateAncestralBirths C hs e he = B ++ [t] := by
        rw [degreeGateAncestralBirths,dite_eq_right hR]
      have hAddr : degreeGateResourceAddress C hs e he=W++[(C.physical t,degreeGatePaintEdge C.φ e)] :=
        degree_gate_birth_address_of_known C hs t ht e he hChild
      have hLen : W.length=B.length :=
        degree_gate_chart_word_length C hs (C.roster.image C.physical) (fun r hr=>mem_image_of_mem _ hr) p hp.1
      let j := i.val
      have hj : j<(B++[t]).length := hA ▸ i.isLt
      have hjW : j<(W++[(C.physical t,degreeGatePaintEdge C.φ e)]).length := by
        simpa [hLen] using hj
      have hGet : (degreeGateAncestralBirths C hs e he)[j] = (B++[t])[j] := by simp [hA]
      rw [hGet]
      have hJR : j<(degreeGateResourceAddress C hs e he).length := by rw [hAddr]; exact hjW
      have hEq : degreeGateAncestorAt (degreeGateResourceAddress C hs e he) ⟨j,hJR⟩ =
          degreeGateAncestorAt (W++[(C.physical t,degreeGatePaintEdge C.φ e)]) ⟨j,hjW⟩ := by
        unfold degreeGateAncestorAt
        simp [hAddr]
      rw [hEq]
      by_cases hjB : j<B.length
      · have hW : j<W.length := hLen.symm ▸ hjB
        rw [List.getElem_append_left hjB,degreeGateAncestorAt,
          List.take_append_of_le_length hW.le,List.getElem_append_left hW]
        have h' := ih p.2 (hp.2.trans_le hTop.le) p hp.1 ⟨j,hjB⟩ rfl
        exact h'
      · have hjE : j=B.length := by simp at hj; omega
        have hjB' : B.length≤j := hjE.ge
        have hjW' : W.length≤j := hLen.symm ▸ hjB'
        rw [List.getElem_append_right hjB',degreeGateAncestorAt,List.getElem_append_right hjW']
        have hTk : (W++[(C.physical t,degreeGatePaintEdge C.φ e)]).take j=W := by
          rw [hjE,←hLen,List.take_left]
        have hb : j-B.length=0 := by omega
        have hwb : j-W.length=0 := by omega
        rw [hTk,show [t][j-B.length]'(by simp [hb])=t by simp [hb],
          show [(C.physical t,degreeGatePaintEdge C.φ e)][j-W.length]'(by simp [hwb]) =
            (C.physical t,degreeGatePaintEdge C.φ e) by simp [hwb]]
        unfold degreeGateCandidateCode
        rw [dite_eq_left ht]
        rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
