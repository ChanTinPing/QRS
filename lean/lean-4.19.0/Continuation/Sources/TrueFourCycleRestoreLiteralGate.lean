module

public import TrueFourCycleRestoreNativeZeroExtra
public import TrueFourCycleRestoreTwoGateAlgebra
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly
open scoped Classical
noncomputable section

/-- An internal face accepts exactly when all independent-lifetime *slots* would
    still be live, unless an earlier accepted internal face has already touched
    one of its edges. Here the leaf input is actual OFF survival, not independence. -/
theorem restore_actual_gate_from_off_leaves {V : Type*} [LinearOrder V]
    (off : Offer→Bool) (g : Graph) (L : List Offer) (prio : Offer→V)
    (hs : L.Pairwise (fun U T=>prio U<prio T)) (T : Offer) (hT : T∈L)
    (hLeaf : ∀ e∈T.edges, untouched g L prio e (prio T) ↔
      restoreForceSafe off g L prio {e} (prio T) ∧
        untouched g (restoreExterior off L) prio e (prio T)) :
    accepted g L T ↔
      (∀ e∈T.edges,untouched g (restoreExterior off L) prio e (prio T)) ∧
      (∀ U ∈ L, off U=true → prio U<prio T → accepted g L U →
        ∀ e∈T.edges,e∉U.edges) := by
  rw [accepted_iff_before prio g L hs hT,eligible_iff_edges]
  change (∀ e∈T.edges,untouched g L prio e (prio T)) ↔ _
  constructor
  · intro h
    exact ⟨fun e he=>((hLeaf e he).mp (h e he)).2,
      fun U hu hb hCut hAcc e he=>((hLeaf e he).mp (h e he)).1
        U hu hb hCut hAcc e (mem_singleton_self e)⟩
  · rintro ⟨hl,hn⟩ e he
    apply (hLeaf e he).mpr
    refine ⟨?_,hl e he⟩
    intro U hU hOff ht hA x hx
    have hEq : x = e := mem_singleton.mp hx
    subst x
    exact hn U hU hOff ht hA e he

/-- In a genuine singly diagonalled rim, any two enabled internal faces share
    the chord; their actual winner flags therefore have the required orientation. -/
theorem restore_two_gate_winner_from_actual_schedule {V : Type*} [LinearOrder V]
    (off : Offer→Bool) (g : Graph) (L : List Offer) (prio : Offer→V)
    (hs : L.Pairwise (fun U T=>prio U<prio T)) (T U : Offer) (hT : T∈L) (hU : U∈L)
    (hOnly : ∀ A∈L,off A=true ↔ A=T ∨ A=U)
    (hUnequal : prio T≠prio U)
    (hShare : ∃ e∈T.edges,e∈U.edges)
    (hLeaf : ∀ A, (A=T ∨ A=U) → ∀ e∈A.edges, untouched g L prio e (prio A) ↔
      restoreForceSafe off g L prio {e} (prio A) ∧
        untouched g (restoreExterior off L) prio e (prio A)) :
    let G := ∀ e∈T.edges,untouched g (restoreExterior off L) prio e (prio T)
    let H := ∀ e∈U.edges,untouched g (restoreExterior off L) prio e (prio U)
    let earlier := decide (prio T<prio U)
    (decide (accepted g L T)=restoreWinsLeft (decide G) (decide H) earlier) ∧
      (decide (accepted g L U)=restoreWinsRight (decide G) (decide H) earlier) := by
  classical
  intro G H earlier
  have hAT := restore_actual_gate_from_off_leaves off g L prio hs T hT (hLeaf T (Or.inl rfl))
  have hAU := restore_actual_gate_from_off_leaves off g L prio hs U hU (hLeaf U (Or.inr rfl))
  obtain ⟨c,hcT,hcU⟩ := hShare
  by_cases hOrder : prio T<prio U
  · have ha : accepted g L T ↔ G := by
      refine hAT.trans ⟨fun h=>h.1,fun h=>⟨h,?_⟩⟩
      intro A hA ho ht
      rcases (hOnly A hA).mp ho with rfl|rfl
      · exact (lt_irrefl _ ht).elim
      · exact (not_lt_of_gt hOrder ht).elim
    have hb : accepted g L U ↔ H ∧ ¬G := by
      refine hAU.trans ⟨?_,?_⟩
      · intro h
        exact ⟨h.1,fun hG=>h.2 T hT ((hOnly T hT).mpr (Or.inl rfl)) hOrder (ha.mpr hG) c hcU hcT⟩
      · rintro ⟨hH,hG⟩
        refine ⟨hH,?_⟩
        intro A hA ho ht ha'
        rcases (hOnly A hA).mp ho with rfl|rfl
        · exact (hG (ha.mp ha')).elim
        · exact (lt_irrefl _ ht).elim
    have hE : earlier=true := decide_eq_true hOrder
    rw [hE]
    by_cases hG : G <;> by_cases hH : H <;>
      simp [restoreWinsLeft,restoreWinsRight,ha,hb,hG,hH]
  · have hOrder' : prio U<prio T := lt_of_le_of_ne (le_of_not_gt hOrder) hUnequal.symm
    have hb : accepted g L U ↔ H := by
      refine hAU.trans ⟨fun h=>h.1,fun h=>⟨h,?_⟩⟩
      intro A hA ho ht
      rcases (hOnly A hA).mp ho with rfl|rfl
      · exact (hOrder ht).elim
      · exact (lt_irrefl _ ht).elim
    have ha : accepted g L T ↔ G ∧ ¬H := by
      refine hAT.trans ⟨?_,?_⟩
      · intro h
        exact ⟨h.1,fun hH=>h.2 U hU ((hOnly U hU).mpr (Or.inr rfl)) hOrder' (hb.mpr hH) c hcT hcU⟩
      · rintro ⟨hG,hH⟩
        refine ⟨hG,?_⟩
        intro A hA ho ht ha'
        rcases (hOnly A hA).mp ho with rfl|rfl
        · exact (lt_irrefl _ ht).elim
        · exact (hH (hb.mp ha')).elim
    have hE : earlier=false := decide_eq_false hOrder
    rw [hE]
    by_cases hG : G <;> by_cases hH : H <;>
      simp [restoreWinsLeft,restoreWinsRight,ha,hb,hG,hH]

end
end JSP960.TrueFourCycle
