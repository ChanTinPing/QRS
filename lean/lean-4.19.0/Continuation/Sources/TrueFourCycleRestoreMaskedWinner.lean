module

public import TrueFourCycleRestoreLiteralGate
public import TrueFourCycleRestoreTerminalReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival.ChronologicalScan
open scoped Classical
noncomputable section

/-- It is legitimate to name both possible restoring faces when only
    one is offered. The absent face is never inserted into the actual
    ON schedule and its eligibility is forced to false. -/
theorem restore_sparse_two_gate_actual_winner {V : Type*} [LinearOrder V]
    (off : Offer→Bool) (g : Graph) (L : List Offer) (prio : Offer→V)
    (hs : L.Pairwise (fun U T=>prio U<prio T)) (T U : Offer)
    (hOnly : ∀ A∈L,off A=true ↔ A=T ∨ A=U)
    (hNe : prio T≠prio U) (hShare : ∃ e∈T.edges,e∈U.edges)
    (hLeaf : ∀ A∈L,(A=T ∨ A=U) → ∀ e∈A.edges,untouched g L prio e (prio A) ↔
       restoreForceSafe off g L prio {e} (prio A) ∧
         untouched g (restoreExterior off L) prio e (prio A)) :
    let G := T∈L ∧ ∀ e∈T.edges,untouched g (restoreExterior off L) prio e (prio T)
    let H := U∈L ∧ ∀ e∈U.edges,untouched g (restoreExterior off L) prio e (prio U)
    let earlier := decide (prio T<prio U)
    (decide (accepted g L T)=restoreWinsLeft (decide G) (decide H) earlier) ∧
      (decide (accepted g L U)=restoreWinsRight (decide G) (decide H) earlier) := by
  intro G H earlier
  have main (A : Offer) (hA : A=T ∨ A=U) :
      accepted g L A ↔ (A∈L ∧ ∀ e∈A.edges,untouched g (restoreExterior off L) prio e (prio A)) ∧
        ∀ Z∈L,off Z=true → prio Z<prio A → accepted g L Z →
          ∀ e∈A.edges,e∉Z.edges := by
    by_cases hAL : A∈L
    · simpa only [hAL,true_and] using
        restore_actual_gate_from_off_leaves off g L prio hs A hAL (hLeaf A hAL hA)
    · have hNo : ¬accepted g L A := fun h=>hAL (accepted_mem_offers g L h)
      simp [hNo,hAL]
  obtain ⟨x,hxT,hxU⟩ := hShare
  have hLeft := main T (Or.inl rfl)
  have hRight := main U (Or.inr rfl)
  by_cases hOrder : prio T<prio U
  · have hG : accepted g L T ↔ G := by
      refine hLeft.trans ⟨fun hg=>hg.1,fun hg=>⟨hg,?_⟩⟩
      intro A ha hb hlt
      rcases (hOnly A ha).mp hb with rfl|rfl
      · exact (lt_irrefl _ hlt).elim
      · exact (not_lt_of_ge hOrder.le hlt).elim
    have hH : accepted g L U ↔ H ∧ ¬G := by
      refine hRight.trans ⟨?_,?_⟩
      · intro hh
        refine ⟨hh.1,fun hg=>?_⟩
        exact hh.2 T hg.1 ((hOnly T hg.1).mpr (Or.inl rfl)) hOrder (hG.mpr hg) x hxU hxT
      · rintro ⟨hh,hg⟩
        refine ⟨hh,?_⟩
        intro A ha hb hlt hacc
        rcases (hOnly A ha).mp hb with rfl|rfl
        · exact (hg (hG.mp hacc)).elim
        · exact (lt_irrefl _ hlt).elim
    have hE : earlier=true := decide_eq_true hOrder
    rw [hE]
    by_cases hg : G <;> by_cases hh : H <;>
      simp [restoreWinsLeft,restoreWinsRight,hG,hH,hg,hh]
  · have hO : prio U<prio T := lt_of_le_of_ne (le_of_not_gt hOrder) hNe.symm
    have hH : accepted g L U ↔ H := by
      refine hRight.trans ⟨fun hh=>hh.1,fun hh=>⟨hh,?_⟩⟩
      intro A ha hb hlt
      rcases (hOnly A ha).mp hb with rfl|rfl
      · exact (hOrder hlt).elim
      · exact (lt_irrefl _ hlt).elim
    have hG : accepted g L T ↔ G ∧ ¬H := by
      refine hLeft.trans ⟨?_,?_⟩
      · intro hg
        refine ⟨hg.1,fun hh=>?_⟩
        exact hg.2 U hh.1 ((hOnly U hh.1).mpr (Or.inr rfl)) hO (hH.mpr hh) x hxT hxU
      · rintro ⟨hg,hh⟩
        refine ⟨hg,?_⟩
        intro A ha hb hlt hacc
        rcases (hOnly A ha).mp hb with rfl|rfl
        · exact (lt_irrefl _ hlt).elim
        · exact (hh (hH.mp hacc)).elim
    have hE : earlier=false := decide_eq_false hOrder
    rw [hE]
    by_cases hg : G <;> by_cases hh : H <;>
      simp [restoreWinsLeft,restoreWinsRight,hG,hH,hg,hh]

/-- The terminal force test may be written for both potential faces,
    even if one is absent: actual acceptance implies membership. -/
theorem restore_masked_terminal_no_force
    (off : Offer→Bool) (g : Graph) (L : List Offer) (T U : Offer)
    (hOnly : ∀ A∈L,off A=true ↔ A=T ∨ A=U) (e : Edge) :
    (∀ A∈L,off A=true → accepted g L A → e∉A.edges) ↔
      (accepted g L T → e∉T.edges) ∧ (accepted g L U → e∉U.edges) := by
  constructor
  · intro h
    constructor
    · intro hAcc
      have hT := accepted_mem_offers g L hAcc
      exact h T hT ((hOnly T hT).mpr (Or.inl rfl)) hAcc
    · intro hAcc
      have hU := accepted_mem_offers g L hAcc
      exact h U hU ((hOnly U hU).mpr (Or.inr rfl)) hAcc
  · rintro ⟨hT,hU⟩ A hA ho
    rcases (hOnly A hA).mp ho with rfl|rfl
    · exact hT
    · exact hU

end
end JSP960.TrueFourCycle
