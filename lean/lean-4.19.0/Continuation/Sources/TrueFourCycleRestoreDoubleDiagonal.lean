module

public import TrueFourCycleRestoreMissingExponent
public import TrueFourCycleHigherOffInducedCellCode
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM
open scoped Classical
noncomputable section

theorem restore_full_six_edges_injective {n : ℕ} (v : HigherOffTuple n)
    (h : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2) :
    Function.Injective (higherOffSixEdges v) := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  have int (a b : Fin n) (hh : a≠b) : a.val≠b.val := fun he=>hh (Fin.ext he)
  have H₁ := int _ _ hab
  have H₂ := int _ _ hac
  have H₃ := int _ _ had
  have H₄ := int _ _ hbc
  have H₅ := int _ _ hbd
  have H₆ := int _ _ hcd
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | simp [higherOffSixEdges,edge_eq_iff,H₁,H₂,H₃,H₄,H₅,H₆,
      Ne.symm H₁,Ne.symm H₂,Ne.symm H₃,Ne.symm H₄,Ne.symm H₅,Ne.symm H₆] at hij

/-- Restriction from the actual six-slot induced support to the four rim slots.
    All entries continue to use the canonical physical edge, not an ordered pair label. -/
def restoreRimIntoSix : Fin 4 ↪ Fin 6 := ⟨![0,3,5,2],by decide⟩

theorem restore_rim_edge_through_six {n : ℕ} (v : HigherOffTuple n) (i : Fin 4) :
    higherOffSixEdges v (restoreRimIntoSix i)=nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i := by
  fin_cases i <;> simp [restoreRimIntoSix,higherOffSixEdges,nativeRimEdges,edge_comm]

/-- Both present diagonals pay six powers even if several rim bits are missing.
    No model-side full diamond count is used for this discard. -/
theorem restore_both_diagonal_six_power {n : ℕ} (v : HigherOffTuple n) (F : Finset Edge)
    (h : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (hA : higherOffSixEdges v 1∈F) (hB : higherOffSixEdges v 4∈F) :
    6≤ F.card+(univ\higherOffCellLive v F).card := by
  let V := higherOffCellLive v F
  let E : Fin 6 ↪ Edge := ⟨higherOffSixEdges v,restore_full_six_edges_injective v h⟩
  let W := V.map (restoreRimIntoSix.trans E)
  have hW : W⊆F := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    change higherOffSixEdges v (restoreRimIntoSix i)∈F
    rw [restore_rim_edge_through_six]
    exact (mem_filter.mp hi).2
  have hN (j : Fin 6) (hj : j=1 ∨ j=4) : E j∉W := by
    intro hM
    obtain ⟨i,_,he⟩ := mem_map.mp hM
    have hI : restoreRimIntoSix i=j := E.injective he
    rcases hj with rfl|rfl <;> fin_cases i <;> exact (by decide : ¬(restoreRimIntoSix _ = _)) hI
  have hAB : E (1:Fin 6)≠E 4 := fun h=> (by decide : (1:Fin 6)≠4) (E.injective h)
  have hSub : insert (E 1) (insert (E 4) W)⊆F :=
    insert_subset (by exact hA) (insert_subset (by exact hB) hW)
  have hNot : E (1:Fin 6)∉insert (E 4) W := fun hh=>
    (mem_insert.mp hh).elim hAB (hN _ (Or.inl rfl))
  have hC := card_le_card hSub
  rw [card_insert_of_not_mem hNot,card_insert_of_not_mem (hN _ (Or.inr rfl)),card_map] at hC
  change 6≤F.card+(univ\V).card
  have hEq : univ\V=Vᶜ := rfl
  rw [hEq,card_compl,Fintype.card_fin]
  have hV : V.card≤4 := by simpa using card_le_univ V
  omega

end
end JSP960.TrueFourCycle
