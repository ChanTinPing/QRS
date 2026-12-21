module

public import TrueFourCycleNonincidentPackExistence
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

theorem nonincident_digit_bounds_of_decoding
    {base : Offer} {seen : List ℕ} {digits : List NonincidentStepDigit} {word : List Offer}
    (h : NonincidentDecodes base seen digits word) (n : ℕ)
    (hLabel : ∀ T∈word,∀ a∈faceVerts T,a<n) :
    digits.length=word.length ∧
      (∀ x∈(digits.map Prod.snd).filterMap asOldDigit,x<seen.length+digits.length) ∧
      (∀ x∈(digits.map Prod.snd).filterMap asFreshDigit,x<n) := by
  induction h with
  | nil => simp
  | @cons base T seen digit digits word x hD hF hTail ih =>
      obtain ⟨hLen,hOld,hNew⟩ := ih (fun U hU=>hLabel U (List.mem_cons_of_mem _ hU))
      have hxFace : x∈faceVerts T := by rw [hF]; simp
      have hxBound := hLabel T List.mem_cons_self x hxFace
      obtain ⟨i,tag⟩ := digit
      cases tag with
      | inl a =>
          have ha : a<seen.length := by
            by_contra hle
            simp [decodeVisibleLabel,List.getElem?_eq_none (le_of_not_gt hle)] at hD
          refine ⟨by simp [hLen],?_,?_⟩
          · intro v hv
            simp only [List.map_cons,List.filterMap_cons,asOldDigit,List.mem_cons] at hv
            rcases hv with rfl|hv
            · simp only [List.length_cons]; omega
            · have hh := hOld v hv
              simp only [appendVisibleLabel,List.length_cons] at hh ⊢
              omega
          · intro v hv
            exact hNew v (by simpa [asFreshDigit] using hv)
      | inr a =>
          have hax : a=x := by
            by_cases hh : a∈seen <;> simp [decodeVisibleLabel,hh] at hD ⊢
            assumption
          refine ⟨by simp [hLen],?_,?_⟩
          · intro v hv
            have hh := hOld v (by simpa [asOldDigit] using hv)
            simp only [appendVisibleLabel,List.length_append,List.length_cons,List.length_nil] at hh ⊢
            omega
          · intro v hv
            simp only [List.map_cons,List.filterMap_cons,asFreshDigit,List.mem_cons] at hv
            rcases hv with rfl|hv
            · simpa only [hax] using hxBound
            · exact hNew v hv

end
end JSP960.TrueFourCycle
