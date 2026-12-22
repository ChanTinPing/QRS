module

public import TrueFourCycleFreshShortBackwardsTaggedWords
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem off_fresh_short_backward_native_move_mem
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (s : OffFreshBackwardState G) (b : OffFreshBackwardMove G T)
    (hFocus : s.1 ∈ physicalFace G T hw b.1)
    (hChild : b.2 ∈ physicalFace G T hw b.1) (hne : b.2≠s.1) :
    b∈offFreshShortBackwardOrdinary G T hw s := by
  change b∈(offFreshShortBackwardIncident G T hw s.1).sigma
    (fun τ=>(physicalFace G T hw τ).erase s.1)
  apply Finset.mem_sigma.mpr
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hFocus⟩,Finset.mem_erase.mpr ⟨hne,hChild⟩⟩

theorem off_fresh_short_backward_native_bad_move_mem
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (s : OffFreshBackwardState G) (b : OffFreshBackwardMove G T) (M : ℕ)
    (hFocus : s.1 ∈ physicalFace G T hw b.1)
    (hChild : b.2 ∈ physicalFace G T hw b.1) (hne : b.2≠s.1)
    (hCap : s.2.card≤M) (hBad : degreeGateThird s.1.val b.1.val∈s.2) :
    b∈offFreshShortBackwardForbidden G T hw M s := by
  rw [offFreshShortBackwardForbidden,ite_eq_left hCap]
  apply Finset.mem_sigma.mpr
  exact ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hFocus⟩,hBad⟩,
      Finset.mem_erase.mpr ⟨hne,hChild⟩⟩

def offFreshActualBackwardLegal {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) : OffFreshBackwardState G→List (OffFreshBackwardMove G T)→Prop
  | _,[]=>True
  | s,b::L=>s.1∈physicalFace G T hw b.1 ∧ b.2∈physicalFace G T hw b.1 ∧
      b.2≠s.1 ∧ offFreshActualBackwardLegal hw (offFreshShortBackwardEnroll s b) L

def offFreshActualBadLabelAt {G : Graph} {T : Finset Offer} :
    OffFreshBackwardState G→List (OffFreshBackwardMove G T)→ℕ→Prop
  | _,[],_=>False
  | s,b::_,0=>degreeGateThird s.1.val b.1.val∈s.2
  | s,b::L,j+1=>offFreshActualBadLabelAt (offFreshShortBackwardEnroll s b) L j

theorem off_fresh_short_actual_word_ordinary_virtual_tag
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ) (M : ℕ)
    (L : List (OffFreshBackwardMove G T)) :
    ∀ s, offFreshActualBackwardLegal hw s L →
    offFreshBackwardWordAccept (offFreshShortBackwardOrdinary G T hw)
      (offFreshShortBackwardForbidden G T hw M) offFreshShortBackwardEnroll L L.length s := by
  induction L with
  | nil => intros; trivial
  | cons b L ih =>
    intro s h
    exact ⟨off_fresh_short_backward_native_move_mem hw s b h.1 h.2.1 h.2.2.1,
      ih _ h.2.2.2⟩

/-- Every original backward word with a repeated/banned real label
is captured at its actual witness position, with all other actual
face choices untouched. A fixed length caps the one-label growth. -/
theorem off_fresh_short_actual_bad_label_tag_accept
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ) (M : ℕ)
    (L : List (OffFreshBackwardMove G T)) :
    ∀ s j, s.2.card+L.length≤M → offFreshActualBackwardLegal hw s L →
      offFreshActualBadLabelAt s L j →
      offFreshBackwardWordAccept (offFreshShortBackwardOrdinary G T hw)
        (offFreshShortBackwardForbidden G T hw M) offFreshShortBackwardEnroll L j s := by
  induction L with
  | nil => intro s j _ _ h; exact h.elim
  | cons b L ih =>
    intro s j hM h hBad
    cases j with
    | zero =>
      exact ⟨off_fresh_short_backward_native_bad_move_mem hw s b M h.1 h.2.1 h.2.2.1
        (by omega) hBad,off_fresh_short_actual_word_ordinary_virtual_tag hw M L _ h.2.2.2⟩
    | succ j =>
      refine ⟨off_fresh_short_backward_native_move_mem hw s b h.1 h.2.1 h.2.2.1,
        ih _ j ?_ h.2.2.2 hBad⟩
      have hs := off_fresh_short_backward_seen_grows_one s b
      simp only [List.length_cons] at hM
      omega

end
end JSP960.TrueFourCycle
