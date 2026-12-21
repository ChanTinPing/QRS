module

-- Source-only: occupied diagonals pay a true extra support edge, not a passive slot.
public import TrueFourCycleHigherOffNativeBinGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM Finset
open scoped Classical
noncomputable section

def adjacentOccupiedInCell {n : ℕ} (v : HigherOffTuple n) (seed : Finset Edge) : Prop :=
  edge v.1.val v.2.2.1.val∈seed ∨ edge v.2.1.val v.2.2.2.val∈seed

theorem adjacent_occupied_five_power_count {n : ℕ} (v : HigherOffTuple n)
    (h : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (seed : Finset Edge) (hOcc : adjacentOccupiedInCell v seed)
    (S : Finset (Fin 4)) (hLive : S⊆higherOffCellLive v seed) :
    5≤seed.card+(Sᶜ\higherOffCellLive v seed).card := by
  obtain ⟨_,_,_,hInj⟩ := higher_off_corners_finite_geometry v h
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
  have int (a b : Fin n) (hh : a≠b) : a.val≠b.val := fun he=>hh (Fin.ext he)
  have H₁ := int _ _ hab
  have H₂ := int _ _ hac
  have H₃ := int _ _ had
  have H₄ := int _ _ hbc
  have H₅ := int _ _ hbd
  have H₆ := int _ _ hcd
  let V := higherOffCellLive v seed
  let e : Fin 4 ↪ Edge := ⟨_,hInj⟩
  have hDiag : ∃ z∈seed,∀ i,z≠e i := by
    rcases hOcc with hAC|hBD
    · refine ⟨_,hAC,?_⟩
      intro i
      fin_cases i <;> simp [e,nativeRimEdges,edge_eq_iff,H₁,H₂,H₃,H₄,H₅,H₆,
        Ne.symm H₁,Ne.symm H₂,Ne.symm H₃,Ne.symm H₄,Ne.symm H₅,Ne.symm H₆]
    · refine ⟨_,hBD,?_⟩
      intro i
      fin_cases i <;> simp [e,nativeRimEdges,edge_eq_iff,H₁,H₂,H₃,H₄,H₅,H₆,
        Ne.symm H₁,Ne.symm H₂,Ne.symm H₃,Ne.symm H₄,Ne.symm H₅,Ne.symm H₆]
  obtain ⟨z,hz,hNot⟩ := hDiag
  have hzV : z∉V.map e := by
    intro hzV
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hzV
    exact hNot i hi.symm
  have hSub : insert z (V.map e)⊆seed := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact hz
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hf
      exact (Finset.mem_filter.mp hi).2
  have hCard : V.card+1≤seed.card := by
    simpa only [Finset.card_insert_of_not_mem hzV,Finset.card_map] using Finset.card_le_card hSub
  have hEq : Sᶜ\V=Vᶜ := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_compl]
    exact ⟨And.right,fun hh=>⟨fun hi=>hh (hLive hi),hh⟩⟩
  change 5≤seed.card+(Sᶜ\V).card
  rw [hEq,Finset.card_compl,Fintype.card_fin]
  have hV : V.card≤4 := by simpa using Finset.card_le_univ V
  omega

#print axioms adjacent_occupied_five_power_count
end
end JSP960.TrueFourCycle
