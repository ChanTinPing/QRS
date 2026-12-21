module

public import TrueFourCycleIndependentOffNativeMinimalDisjointSixSlotIntervals
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The birth parent and child are the cut resources immediately
before and after its own literal atlas slot. Thus a switch marks
both that slot and its potential successor, not an arbitrary
physical edge with the same label. -/
theorem off_native_atlas_literal_birth_cuts
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (h : OffShortAtlasArm C s W e) (j : ℕ) (q : Offer) (child : Edge)
    (hAt : W[j]?=some (q,child)) :
    offNativeAtlasCutResource s W j=degreeGateBirthParent q ∧
    offNativeAtlasCutResource s W (j+1)=child ∧ child.2=q.c := by
  induction h generalizing j q child with
  | empty => simp at hAt
  | step hm hb hTail ih =>
    rename_i m t e V
    cases j with
    | zero =>
      have hEq : (m,t)=(q,child) := by simpa using hAt
      have hQ : m=q := congrArg Prod.fst hEq
      have hE : t=child := congrArg Prod.snd hEq
      subst q
      subst child
      exact ⟨rfl,rfl,degree_gate_child_top m t hb⟩
    | succ j =>
      have hAt' : V[j]?=some (q,child) := by simpa using hAt
      have h1 : offNativeAtlasCutResource (degreeGateBirthParent m) ((m,t)::V) (j+1)=
          offNativeAtlasCutResource t V j := by
        cases j with
        | zero => simp [offNativeAtlasCutResource]
        | succ n =>
          have hn : n+1 < V.length := (List.getElem?_eq_some_iff.mp hAt').choose
          simp [offNativeAtlasCutResource, List.getElem?_eq_getElem (show n < V.length by omega)]
      have h2 : offNativeAtlasCutResource (degreeGateBirthParent m) ((m,t)::V) (j+1+1)=
          offNativeAtlasCutResource t V (j+1) := by simp [offNativeAtlasCutResource,hAt']
      rw [h1,h2]
      exact ih j q child hAt'

/-- A named later positive top fixes its unique original cut slot.
This is the deterministic predecessor used by both ordinary-spoke
and two-extra actual selectors. -/
theorem off_native_atlas_parent_child_at_named_birth
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge)) (h : OffShortAtlasArm C s W e)
    (q : Offer) (child : Edge) (hMem : (q,child)∈W) :
    ∃ j<W.length,W[j]?=some (q,child) ∧
      offNativeAtlasCutResource s W j=degreeGateBirthParent q ∧
      offNativeAtlasCutResource s W (j+1)=child ∧ child.2=q.c := by
  obtain ⟨j,hAt⟩ := List.mem_iff_getElem?.mp hMem
  have hj : j<W.length := (List.getElem?_eq_some_iff.mp hAt).choose
  exact ⟨j,hj,hAt,off_native_atlas_literal_birth_cuts C s e W h j q child hAt⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
