module

public import TrueFourCycleIndependentOffShortSoleAliasActualReturnLiveWheel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- On a fixed real pair of positive words, every live offering
on their common terminal edge with one label outside the full
physical footprint is admitted at both real marked addresses.
In particular neither parent omission needs an extra paid draw. -/
theorem off_short_actual_fresh_tip_replacement
    (T : Finset Offer) (d : ℕ) (e f : Edge) (W V : DegreeGateWord)
    (σ : Offer)
    (hW : degreeGateAllowedWord T e none W)
    (hV : degreeGateAllowedWord T e none V)
    (hWL : W.length<d) (hVL : V.length<d)
    (hEW : degreeGateWordEnd e W=f) (hEV : degreeGateWordEnd e V=f)
    (hLive : σ∈T) (hInc : f∈σ.edges)
    (hFresh : ∃ x∈faceVerts σ,x∉offNativePairFootprint e W V) :
    DegreeGateWordOfferOK T e d W σ ∧ DegreeGateWordOfferOK T e d V σ := by
  obtain ⟨x,hx,hOut⟩ := hFresh
  have hOutside (P : DegreeGateWord) (hP : offRawFaceVerts P⊆offNativePairFootprint e W V) :
      some σ≠degreeGateWordLast none P := by
    intro h
    unfold degreeGateWordLast at h
    cases hlast : P.getLast? with
    | none => simp [hlast] at h
    | some last =>
      have hσ : σ=last.1 := by simpa [hlast] using h
      have hm := List.mem_of_getLast? hlast
      have hMem (z : Offer×Edge) : ∀ P : DegreeGateWord,z∈P→faceVerts z.1⊆offRawFaceVerts P := by
        intro P
        induction P with
        | nil => simp
        | cons p P ih =>
          intro h
          rcases List.mem_cons.mp h with rfl|h
          · exact Finset.subset_union_left
          · exact (ih h).trans Finset.subset_union_right
      exact hOut (hP (hMem last P hm (by simpa [hσ] using hx)))
  have hInW' : offRawFaceVerts W⊆offNativePairFootprint e W V := by
    intro y hy
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  have hInV : offRawFaceVerts V⊆offNativePairFootprint e W V := Finset.subset_union_right
  exact ⟨⟨hW,hWL,hLive,hOutside W hInW',hEW.symm ▸ hInc⟩,
    ⟨hV,hVL,hLive,hOutside V hInV,hEV.symm ▸ hInc⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
