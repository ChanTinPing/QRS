module

public import TrueFourCycleIndependentOffShortPortMultiplicity
public import TrueFourCycleIndependentOffFreshAtlasIncomparability
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Appending a dummy exit exposes the terminal clock as an ancestor
without changing that clock's address. The exit itself is irrelevant. -/
theorem off_short_terminal_shared_iff_strict (W V : DegreeGateWord)
    (τ : Offer) (j : Edge) :
    DegreeGateSharedIndex (W++[(τ,j)]) V W.length ↔
      DegreeGateStrictCone (W,τ) V := by
  have hW : W.length < (W++[(τ,j)]).length := by simp
  have hAt : degreeGateAncestorAt (W++[(τ,j)]) ⟨W.length,hW⟩=(W,τ) := by
    unfold degreeGateAncestorAt
    simp [List.getElem_append_right]
  rw [degree_gate_ancestor_at_all]
  constructor
  · rintro ⟨_,hV,hs⟩
    exact ⟨⟨W.length,hV⟩,hs.symm.trans hAt⟩
  · rintro ⟨i,hi⟩
    have he := congrArg (fun q : DegreeGateWordOffer=>q.1.length) hi
    have hie : i.val = W.length := (degree_gate_ancestor_at_length V i).symm.trans he
    refine ⟨hW,hie ▸ i.isLt,?_⟩
    have hFin : (⟨W.length,hie ▸ i.isLt⟩ : Fin V.length)=i := Fin.ext hie.symm
    rw [hFin,hAt,hi]

/-- Exact original ordered mark test. In particular, a zero local arm
is not rejected if its terminal address is not the other's next read. -/
theorem off_short_terminal_nonnested_iff (W V : DegreeGateWord)
    (τ : Offer) (j j' : Edge) (hne : W ≠ V) :
    (¬DegreeGateClockCone (W,τ) (V,τ) ∧ ¬DegreeGateClockCone (V,τ) (W,τ)) ↔
      (¬DegreeGateSharedIndex (W++[(τ,j)]) V W.length ∧
        ¬DegreeGateSharedIndex (V++[(τ,j')]) W V.length) := by
  have h₁ : (W,τ) ≠ ((V,τ) : DegreeGateWordOffer) :=
    fun h=>hne (congrArg Prod.fst h)
  have h₂ : (V,τ) ≠ ((W,τ) : DegreeGateWordOffer) := Ne.symm h₁
  simp only [DegreeGateClockCone,h₁,h₂,false_or,off_short_terminal_shared_iff_strict]

/-- If the common positive fork has already used two different children,
both terminal marks are nonnested, even when one positive suffix is empty. -/
theorem off_short_different_children_nonnested (D : OffShortRawParts) (τ : Offer)
    (hD : D.leftStart ≠ D.rightStart) :
    ¬DegreeGateClockCone (D.leftWord,τ) (D.rightWord,τ) ∧
      ¬DegreeGateClockCone (D.rightWord,τ) (D.leftWord,τ) := by
  have hNoPrefix (X Y : DegreeGateWord) (l r : Edge) (hlr : l ≠ r)
      (h : (D.earlier++[(D.terminal,l)]++X) <+: (D.earlier++[(D.terminal,r)]++Y)) :
      False := by
    obtain ⟨Z,hZ⟩ := h
    have he := congrArg (List.take (D.earlier.length+1)) hZ
    have hEq : (D.terminal,l)=(D.terminal,r) := by
      have ht := congrArg (List.drop D.earlier.length) he
      simpa [List.append_assoc,List.take_append,List.length_append] using ht
    exact hlr (congrArg Prod.snd hEq)
  constructor
  · rintro (he|⟨j,Z,he⟩)
    · exact hNoPrefix D.left D.right _ _ hD ⟨[], by
        simpa [OffShortRawParts.leftWord,OffShortRawParts.rightWord] using congrArg Prod.fst he⟩
    · exact hNoPrefix D.left D.right _ _ hD ⟨[(τ,j)]++Z, by
        simpa [OffShortRawParts.leftWord,OffShortRawParts.rightWord,List.append_assoc] using he⟩
  · rintro (he|⟨j,Z,he⟩)
    · exact hNoPrefix D.right D.left _ _ (Ne.symm hD) ⟨[], by
        simpa [OffShortRawParts.leftWord,OffShortRawParts.rightWord] using congrArg Prod.fst he⟩
    · exact hNoPrefix D.right D.left _ _ (Ne.symm hD) ⟨[(τ,j)]++Z, by
        simpa [OffShortRawParts.leftWord,OffShortRawParts.rightWord,List.append_assoc] using he⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy