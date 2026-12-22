module

public import TrueFourCycleNonincidentActualRosterEntry
public import TrueFourCycleNonincidentRecoveredRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nonincidentCanonicalWord (start : Offer) (seen : List ℕ)
    (digits : List NonincidentStepDigit) : Option (List Offer) := by
  classical
  exact if h : ∃ w,NonincidentDecodes start seen digits w then some (Classical.choose h) else none

theorem nonincident_canonical_word_eq (start : Offer) (seen : List ℕ)
    {digits : List NonincidentStepDigit} {word : List Offer}
    (h : NonincidentDecodes start seen digits word) :
    nonincidentCanonicalWord start seen digits=some word := by
  classical
  unfold nonincidentCanonicalWord
  have hh : ∃ w,NonincidentDecodes start seen digits w := ⟨word,h⟩
  rw [dite_eq_left hh]
  exact congrArg some (NonincidentDecodes.unique (Classical.choose_spec hh) h)

/-- Code is chosen before the prefix exposing its host tape; the actual
conditional fiber no longer gets to choose which word the code means. -/
def nonincidentCanonicalFiber
    {g : Graph} {os : List Offer} {m n ℓ b d : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (label : Fin m≃OfferType os) (i : Fin m) (B k ξ : ℕ) (seen : List ℕ)
    (c : NonincidentPaidCode n ℓ b d) : Set (OfferType os×Bool→ℝ) :=
  match nonincidentCanonicalWord (label i).val seen (unpackNonincidentDigits c.1) with
  | none => ∅
  | some word => nativeWordRoster (label:=label) (i:=i) B hinit k (faceVerts (label i).val)
      ξ ℓ (word.map (Prod.mk .left)) c.2.val

theorem actual_nonincident_event_in_canonical_fiber
    {g : Graph} {os : List Offer} {m n ℓ b d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (label : Fin m≃OfferType os) (i : Fin m)
    (B k ξ : ℕ) (seen : List ℕ) (c : NonincidentPaidCode n ℓ b d)
    (word : List Offer) (hLen : (word.map (Prod.mk ForwardArm.left)).length=ℓ)
    (hD : NonincidentDecodes (label i).val seen (unpackNonincidentDigits c.1) word)
    (r : OfferType os×Bool→ℝ)
    (W : NativeForwardWord os label i (word.map (Prod.mk .left)))
    (hR : r∈W.rosterEvent B hinit k (faceVerts (label i).val) ξ
      (c.2.val.map (finCongr hLen.symm).toEmbedding)) :
    r∈nonincidentCanonicalFiber hinit label i B k ξ seen c := by
  classical
  unfold nonincidentCanonicalFiber
  rw [nonincident_canonical_word_eq _ _ hD]
  change r∈nativeWordRoster (label:=label) (i:=i) B hinit k (faceVerts (label i).val)
    ξ ℓ (word.map (Prod.mk .left)) c.2.val
  unfold nativeWordRoster
  rw [dite_eq_left hLen.symm,dite_eq_left (Nonempty.intro W)]
  have h (V : NativeForwardWord os label i (word.map (Prod.mk .left))) :
      r∈V.rosterEvent B hinit k (faceVerts (label i).val) ξ
        (c.2.val.map (finCongr hLen.symm).toEmbedding) := by
    rw [Subsingleton.elim V W]
    exact hR
  exact h _

end
end JSP960.TrueFourCycle
