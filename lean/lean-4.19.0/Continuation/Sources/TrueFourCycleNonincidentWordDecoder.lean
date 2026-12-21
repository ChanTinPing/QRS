module

public import TrueFourCycleForwardEnumeration
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

/-- At each step the selector identifies one of the preceding face's three
edges. A right digit is a new physical label; a left digit indexes the
bounded roster of already seen labels. -/
abbrev NonincidentStepDigit := Fin 3 × Sum ℕ ℕ

def nonincidentPreviousEdge (base : Offer) (i : Fin 3) : Edge :=
  base.edges.get ⟨i.val,i.isLt⟩

def decodeVisibleLabel (seen : List ℕ) : Sum ℕ ℕ → Option ℕ
  | .inl j => seen[j]?
  | .inr x => if x ∈ seen then none else some x

def appendVisibleLabel (seen : List ℕ) (digit : Sum ℕ ℕ) : List ℕ :=
  match digit with
  | .inl _ => seen
  | .inr x => seen++[x]

inductive NonincidentDecodes : Offer → List ℕ → List NonincidentStepDigit → List Offer → Prop
  | nil (base : Offer) (seen : List ℕ) : NonincidentDecodes base seen [] []
  | cons {base T : Offer} {seen : List ℕ} {digit : NonincidentStepDigit}
      {digits : List NonincidentStepDigit} {word : List Offer} {x : ℕ}
      (hDigit : decodeVisibleLabel seen digit.2=some x)
      (hFace : faceVerts T =
        {(nonincidentPreviousEdge base digit.1).1,(nonincidentPreviousEdge base digit.1).2,x})
      (hTail : NonincidentDecodes T (appendVisibleLabel seen digit.2) digits word) :
      NonincidentDecodes base seen (digit::digits) (T::word)

theorem NonincidentDecodes.unique {base : Offer} {seen : List ℕ}
    {digits : List NonincidentStepDigit} {word word' : List Offer}
    (h : NonincidentDecodes base seen digits word) (h' : NonincidentDecodes base seen digits word') :
    word=word' := by
  induction h generalizing word' with
  | nil => cases h'; rfl
  | @cons base T seen digit digits word x hD hF hTail ih =>
      cases h' with
      | @cons _ U _ _ _ word' y hD' hF' hTail' =>
          have hx : x=y := Option.some.inj (hD.symm.trans hD')
          have hTU : T=U := offer_eq_of_verts_eq (hF.trans (by rw [hx,hF']))
          subst U
          exact congrArg (List.cons T) (ih hTail')

/-- Greedy code construction for the actual linked word; the explicit
fresh/old test is on the word-only chronology, not on full assay reads. -/
theorem nonincident_linked_word_encodes
    (base : Offer) (word : List Offer) (seen : List ℕ)
    (hLinks : forwardOrdinaryLinks base word) :
    ∃ digits,NonincidentDecodes base seen digits word := by
  classical
  induction word generalizing base seen with
  | nil => exact ⟨[],.nil _ _⟩
  | cons T word ih =>
      have hLink : ¬ Disjoint (faceEdges base) (faceEdges T) ∧ forwardOrdinaryLinks T word := hLinks
      obtain ⟨e,heB,heT⟩ := Finset.not_disjoint_iff.mp hLink.1
      obtain ⟨j,hj,hGet⟩ := List.mem_iff_getElem.mp (mem_faceEdges.mp heB)
      let sel : Fin 3 := ⟨j,by simpa [Offer.edges] using hj⟩
      have hs : nonincidentPreviousEdge base sel=e := hGet
      obtain ⟨ha,hb⟩ := face_edge_endpoints heT
      have hab : e.1≠e.2 := by
        have hMem := mem_faceEdges.mp heT
        rcases T with ⟨a,b,c,hab,hbc⟩
        simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hMem
        rcases hMem with rfl|rfl|rfl
        · exact hab.ne
        · exact hbc.ne
        · exact (hab.trans hbc).ne
      obtain ⟨x,_,_,_,hF⟩ := third_vertex ha hb hab
      by_cases hx : x∈seen
      · obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨digits,hdigits⟩ := ih T seen hLink.2
        refine ⟨(sel,.inl i)::digits,.cons (x:=x) ?_ ?_ hdigits⟩
        · simp [decodeVisibleLabel,List.getElem?_eq_getElem hi,hget]
        · simpa only [hs] using hF
      · obtain ⟨digits,hdigits⟩ := ih T (seen++[x]) hLink.2
        refine ⟨(sel,.inr x)::digits,.cons (x:=x) ?_ ?_ hdigits⟩
        · simp [decodeVisibleLabel,hx]
        · simpa only [hs] using hF

end
end JSP960.TrueFourCycle
