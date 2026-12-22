module

public import TrueFourCycleNonincidentActualBits
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

theorem nonincident_recorded_word_of_pointwise_predecessors
    (base : Offer) (V : List PivotVisit)
    (hPrev : ∀ i : Fin V.length,
      edge ((V.get i).pivot false) ((V.get i).pivot true) ∈
        faceEdges ((base::V.map PivotVisit.face).get
          ⟨i.val,by simp⟩)) :
    NonincidentRecordedWord base V := by
  induction V generalizing base with
  | nil => exact .nil _
  | cons v vs ih =>
      apply NonincidentRecordedWord.cons
      · simpa using hPrev ⟨0,by simp⟩
      · apply ih v.face
        intro j
        simpa using hPrev j.succ

theorem nonincident_old_rail_eq_old_bit_count (digits : List (Sum ℕ ℕ)) :
    (digits.filterMap asOldDigit).length=((digits.map isOldDigit).filter id).length := by
  induction digits with
  | nil => rfl
  | cons a as ih =>
      rw [List.filterMap_cons]
      cases a <;> simp [asOldDigit,isOldDigit,ih]

/-- The b in the paid finite alphabet is exactly the literal old count.
Consequently the support contribution uses exactly two edges for each
of the ℓ−b actual births, not an assumed independent number of births. -/
theorem nonincident_recorded_pack_exact
    (n : ℕ) (base : Offer) (V : List PivotVisit) (seen : List ℕ)
    (hSeed : seen.length≤4) (hV : NonincidentRecordedWord base V)
    (hBound : ∀ v∈V,∀ x∈faceVerts v.face,x<n) :
    let b := ((wordOldBits seen.toFinset V).filter id).length
    ∃ c : NonincidentWordCode n V.length b,
      NonincidentDecodes base seen (unpackNonincidentDigits c) (V.map PivotVisit.face) ∧
      (firstIntroductions seen.toFinset V).length=V.length-b := by
  intro b
  obtain ⟨digits,hD,hBits⟩ := actual_nonincident_visit_digits hV seen
  have hLab : ∀ T∈V.map PivotVisit.face,∀ x∈faceVerts T,x<n := by
    intro T hT
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hT
    exact hBound v hv
  obtain ⟨hLen',hOld,hFresh⟩ := nonincident_digit_bounds_of_decoding hD n hLab
  have hLen : digits.length=V.length := by simpa using hLen'
  have hRail : ((digits.map Prod.snd).filterMap asOldDigit).length=b := by
    rw [nonincident_old_rail_eq_old_bit_count,hBits]
  have hCount (ℓ : ℕ) (h : digits.length=ℓ) : (nonincidentOldPositions digits h).card=b := by
    subst ℓ
    exact (nonincident_old_positions_card digits).trans hRail
  obtain ⟨c,hC⟩ := nonincident_pack_exists digits hLen (hCount _ hLen) hRail
    (fun x hx=>by have h := hOld x hx; omega) hFresh
  refine ⟨c,hC.symm ▸ hD,?_⟩
  have hPart := word_only_old_and_birth_partition seen.toFinset V
  change b+(firstIntroductions seen.toFinset V).length=V.length at hPart
  omega

end
end JSP960.TrueFourCycle
