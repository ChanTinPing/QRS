module

public import TrueFourCycleNonincidentCanonicalSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem nonincident_canonical_code_support_cap
    {n ℓ b d : ℕ} (seed : Finset Edge) (start : Offer) (seen : List ℕ)
    (c : NonincidentPaidCode n ℓ b d) :
    (nonincidentCanonicalSupport seed start seen c).card≤seed.card+3*ℓ := by
  classical
  let digits := unpackNonincidentDigits c.1
  have hLen : digits.length≤ℓ := by
    unfold digits unpackNonincidentDigits
    simp only [List.length_zip,List.length_ofFn]
    exact min_le_left _ _
  unfold nonincidentCanonicalSupport nonincidentCanonicalWord
  split
  · rename_i h
    have length_eq {v : Offer} {S : List ℕ} {ds : List NonincidentStepDigit} {w : List Offer}
        (h : NonincidentDecodes v S ds w) : ds.length=w.length := by
      induction h with
      | nil => rfl
      | cons hDigit hFace hTail ih => simp only [List.length_cons,ih]
    have hD : digits.length=(Classical.choose h).length := length_eq (Classical.choose_spec h)
    exact (nonincident_word_face_support_card_upper seed (Classical.choose h)).trans (by omega)
  · simp

end
end JSP960.TrueFourCycle
