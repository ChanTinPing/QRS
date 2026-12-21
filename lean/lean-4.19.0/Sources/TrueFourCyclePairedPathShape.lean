module

public import TrueFourCyclePairedPriorOrder
@[expose] public section

/-! On the genuine physical pivotal route, every cut after the
singleton entrance has exactly two focus resources and omits its
physical parent. This is the geometric precondition for Q² payment. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

def legalRootOrChildFocus (P : Presentation O C g os) (c : C) : Prop :=
  (P.data c).focus.card = 1 ∨
    ∃ parent, (P.data c).parent = some parent ∧ (P.data c).focus ⊆ faceEdges parent

theorem actual_chronological_child_has_pair
    (P : Presentation O C g os) {c : C} {o : O}
    (hC : legalRootOrChildFocus P c) (ho : o ∈ P.catalog c) :
    (P.data (P.next o)).focus.card = 2 ∧ legalRootOrChildFocus P (P.next o) := by
  classical
  let F := (P.data c).focus
  let T := P.kind o
  have hs := P.sound c o ho
  obtain ⟨x,hx,hxT⟩ := hs.2.2
  have hLow : 1 ≤ (faceEdges T ∩ F).card := by
    exact Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨mem_faceEdges.mpr hxT,hx⟩⟩
  have hHigh : (faceEdges T ∩ F).card ≤ 1 := by
    rcases hC with hS | ⟨U,hU,hSub⟩
    · exact (Finset.card_le_card Finset.inter_subset_right).trans_eq hS
    · by_contra! h
      obtain ⟨e,he,f,hf,hn⟩ := Finset.one_lt_card.mp h
      obtain ⟨heT,heF⟩ := Finset.mem_inter.mp he
      obtain ⟨hfT,hfF⟩ := Finset.mem_inter.mp hf
      have heq : T = U := offer_eq_of_two_edges hn heT hfT (hSub heF) (hSub hfF)
      change P.kind o = U at heq
      exact hs.2.1 (heq.symm ▸ hU.symm)
  have hCard := Finset.card_sdiff_add_card_inter (faceEdges T) F
  rw [faceEdges_card] at hCard
  constructor
  · rw [P.childFocus c o ho]
    change (faceEdges T \ F).card = 2
    omega
  · refine Or.inr ⟨T,P.childParent c o ho,?_⟩
    rw [P.childFocus c o ho]
    exact Finset.sdiff_subset

def pivotalCallerPath (P : Presentation O C g os) : C → List O → List (C × O)
  | _, [] => []
  | c, o::rest => (c,o) :: pivotalCallerPath P (P.next o) rest

theorem pairedPivotPath_actual_callers
    (P : Presentation O C g os) (mark : Offer)
    (k : ℕ) {left right : O → V} {t : V} {c : C} {path : List O}
    (hLegal : legalRootOrChildFocus P c)
    (h : PairedPivotPath (P.catalog ∘ P.next) P.kind mark k left right t (P.catalog c) path) :
    (∀ q ∈ pivotalCallerPath P c path, q.2 ∈ P.catalog q.1) ∧
    ∀ q ∈ (pivotalCallerPath P c path).tail, (P.data q.1).focus.card = 2 := by
  induction k generalizing left right t c path with
  | zero => cases h
  | succ k ih =>
    cases path with
    | nil => cases h
    | cons o ps =>
      rcases h with ⟨ho,_,_,_,_,_,hB⟩
      rcases hB with ⟨_,rfl⟩ | ⟨_,_,_,hTail⟩
      · simpa [pivotalCallerPath] using ho
      · obtain ⟨hPair,hLegal'⟩ := actual_chronological_child_has_pair P hLegal ho
        obtain ⟨hC,hP⟩ := ih hLegal' hTail
        constructor
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ho
          · exact hC q hq
        · intro q hq
          cases ps with
          | nil => cases hq
          | cons z zs =>
            change q ∈ (P.next o,z)::pivotalCallerPath P (P.next z) zs at hq
            rcases List.mem_cons.mp hq with rfl | hr
            · exact hPair
            · exact hP q hr

end
end JSP960.TrueFourCycle

