module

public import TrueFourCycleNonincidentDigitBounds
public import Mathlib.Data.Fintype.Fin
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
noncomputable section

theorem nonincident_old_positions_card
    (digits : List NonincidentStepDigit) :
    (nonincidentOldPositions digits rfl).card=
      ((digits.map Prod.snd).filterMap asOldDigit).length := by
  induction digits with
  | nil => simp [nonincidentOldPositions]
  | cons a ds ih =>
      refine (Fin.card_filter_univ_succ (n := ds.length)
        (fun j => isOldDigit (finiteDigitAt (a::ds) rfl j).2 = true)).trans ?_
      obtain ⟨i,b⟩ := a
      cases b <;>
        simpa [nonincidentOldPositions,finiteDigitAt,List.filterMap_cons,isOldDigit,asOldDigit] using! ih

/-- Every one-arm physical word with labels below n and four initial
roots now has a literal packed code, with b its exact old positions. -/
theorem nonincident_bounded_word_has_packed_code
    (n : ℕ) (base : Offer) (seen : List ℕ) (word : List Offer)
    (hSeen : seen.length≤4) (hLinks : forwardOrdinaryLinks base word)
    (hLabel : ∀ T∈word,∀ a∈JSP960.BookJointSurvival.faceVerts T,a<n) :
    ∃ b : ℕ,∃ c : NonincidentWordCode n word.length b,
      NonincidentDecodes base seen (unpackNonincidentDigits c) word := by
  obtain ⟨digits,hd⟩ := nonincident_linked_word_encodes base word seen hLinks
  obtain ⟨hLen,hOld,hFresh⟩ := nonincident_digit_bounds_of_decoding hd n hLabel
  let b := ((digits.map Prod.snd).filterMap asOldDigit).length
  have hCount (ℓ : ℕ) (h : digits.length=ℓ) : (nonincidentOldPositions digits h).card=b := by
    subst ℓ
    exact nonincident_old_positions_card digits
  have hPos := hCount word.length hLen
  obtain ⟨c,hC⟩ := nonincident_pack_exists digits hLen hPos rfl
    (fun x hx=>by have h := hOld x hx; omega) hFresh
  exact ⟨b,c,hC.symm ▸ hd⟩

end
end JSP960.TrueFourCycle
