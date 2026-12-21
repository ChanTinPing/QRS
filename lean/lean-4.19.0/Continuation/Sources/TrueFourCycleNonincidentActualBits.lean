module

public import TrueFourCycleNonincidentDigitCard
public import TrueFourCycleNonincidentOldPartition
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
noncomputable section

/-- The predecessor edge here is not a newly chosen edge: it is the
edge recorded in the actual physical caller. -/
inductive NonincidentRecordedWord : Offer → List PivotVisit → Prop
  | nil (base : Offer) : NonincidentRecordedWord base []
  | cons {base : Offer} {v : PivotVisit} {tail : List PivotVisit}
      (hPrev : edge (v.pivot false) (v.pivot true) ∈ faceEdges base)
      (hTail : NonincidentRecordedWord v.face tail) :
      NonincidentRecordedWord base (v::tail)

theorem actual_nonincident_visit_digits
    {base : Offer} {V : List PivotVisit} (hV : NonincidentRecordedWord base V) (seen : List ℕ) :
    ∃ digits,NonincidentDecodes base seen digits (V.map PivotVisit.face) ∧
      (digits.map Prod.snd).map isOldDigit=wordOldBits seen.toFinset V := by
  classical
  induction hV generalizing seen with
  | nil => exact ⟨[],.nil _ _,rfl⟩
  | @cons base v tail hp ht ih =>
      obtain ⟨j,hj,hGet⟩ := List.mem_iff_getElem.mp (mem_faceEdges.mp hp)
      let sel : Fin 3 := ⟨j,by simpa [Offer.edges] using hj⟩
      have hs : nonincidentPreviousEdge base sel=edge (v.pivot false) (v.pivot true) := hGet
      have hFace : faceVerts v.face =
          {(nonincidentPreviousEdge base sel).1,(nonincidentPreviousEdge base sel).2,v.third} := by
        rw [hs,v.verts]
        rcases le_total (v.pivot false) (v.pivot true) with h|h
        · rw [edge_of_le h]
          ext a
          simp [or_left_comm,or_comm,or_assoc]
        · rw [edge_comm (v.pivot false) (v.pivot true),edge_of_le h]
          ext a
          simp [or_left_comm,or_comm,or_assoc]
      by_cases hOld : v.third∈seen
      · obtain ⟨j,hj,hGet⟩ := List.mem_iff_getElem.mp hOld
        obtain ⟨d,hD,hBits⟩ := ih seen
        have hIns : insert v.third seen.toFinset=seen.toFinset :=
          Finset.insert_eq_of_mem (List.mem_toFinset.mpr hOld)
        refine ⟨(sel,.inl j)::d,.cons (x:=v.third) ?_ hFace hD,?_⟩
        · simp [decodeVisibleLabel,List.getElem?_eq_getElem hj,hGet]
        · simp [isOldDigit,wordOldBits,hOld,hIns,hBits]
      · obtain ⟨d,hD,hBits⟩ := ih (seen++[v.third])
        have hIns : (seen++[v.third]).toFinset=insert v.third seen.toFinset := by
          ext a
          simp [or_comm]
        refine ⟨(sel,.inr v.third)::d,.cons (x:=v.third) ?_ hFace hD,?_⟩
        · simp [decodeVisibleLabel,hOld]
        · simp [isOldDigit,wordOldBits,hOld,hBits,hIns]

end
end JSP960.TrueFourCycle
