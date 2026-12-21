module

public import TrueFourCycleRestoreForcedPhysical
public import BookJointSurvivalZeroBranch
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.Actual

section
variable {O C V : Type*} [LinearOrder V] {g : Graph} {L : List Offer}

theorem restore_internal_endpoints {T : Offer} {e : Edge} (he : e ∈ T.edges) :
    e.1 ∈ faceVerts T ∧ e.2 ∈ faceVerts T := by
  simp only [Offer.edges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl <;> simp [faceVerts]

/-- On a fresh exterior trace, a reached child cannot contain a forced internal edge.
    This uses initial vertex coverage and not a globally tree-like host. -/
theorem restore_force_safe_at_fresh_invocation (off : Offer→Bool)
    (P : Presentation O C g (restoreExterior off L))
    (start : Finset ℕ) (word : List (Action C O)) (hc : Chronology P start word)
    (hf : AllFresh P start word) (hCanon : ∀ e∈g,e.1<e.2)
    (hInt : ∀ T∈L,off T=true → faceVerts T⊆start)
    (prio : Offer→V) (c : C) (o : O) (hInv : Action.invoke c o∈word) :
    restoreForceSafe off g L prio (P.data (P.next o)).focus (prio (P.kind o)) := by
  obtain ⟨pre,after,hW⟩ := List.append_of_mem hInv
  have hCh := (hW ▸ hc : Chronology P start (pre++Action.invoke c o::after)).at_invoke P
  have hFresh := hf pre after c o hW
  intro T hT ho _ _ e he hIT
  have hB := restore_internal_endpoints hIT
  have hIncl := advance_extends P start pre
  exact fresh_child_not_known P hCanon hCh.1 hCh.2 hFresh he
    ⟨hIncl (hInt T hT ho hB.1),hIncl (hInt T hT ho hB.2)⟩

/-- Literal ON focus equals its actual OFF focus and the absence of an earlier
    scheduled internal removal of a focus edge. Freshness is demanded only
    of the reached OFF invocations recorded in this word; no joint probe
    independence is assumed. -/
theorem restore_clean_forced_leaf (off : Offer→Bool)
    (P : Presentation O C g (restoreExterior off L)) (hg : g.Nodup)
    (hCanon : ∀ e∈g,e.1<e.2) (prio : Offer→V)
    (hs : L.Pairwise (fun U T=>prio U<prio T))
    (start : Finset ℕ) (word : List (Action C O)) (hc : Chronology P start word)
    (hf : AllFresh P start word) (hInt : ∀ T∈L,off T=true → faceVerts T⊆start)
    (j : ℕ) (c : C) (t : V)
    (hWord : (timed (prio ∘ P.kind) P.catalog P.next j c t).1 ⊆ word)
    (hNo : ¬RawReach (prio ∘ P.kind) P.catalog P.next j c t)
    (hpar : ∀ T,(P.data c).parent=some T → prio T=t) :
    focusAlive g L prio (P.data c).focus t ↔
      restoreForceSafe off g L prio (P.data c).focus t ∧
      focusAlive g (restoreExterior off L) prio (P.data c).focus t := by
  classical
  let ok (d : C) (u : V) := decide (restoreForceSafe off g L prio (P.data d).focus u)
  have hON : (restoreForcedTimed ok (prio ∘ P.kind) P.catalog P.next j c t).2=true ↔ _ :=
    restore_forced_timed_is_ON off L P hg prio hs j c t hNo hpar
  have hsOff : (restoreExterior off L).Pairwise (fun U T=>prio U<prio T) := hs.filter _
  have hOFF := timed_actual_of_exhaustion P hg prio hsOff j c t hNo hpar
  rw [←hON,←hOFF]
  by_cases hS : restoreForceSafe off g L prio (P.data c).focus t
  · have hR : ok c t=true := decide_eq_true hS
    have hEq := restore_forced_timed_eq_of_safe_trace ok (prio ∘ P.kind) P.catalog P.next j c t hR
      (fun d o ho=>decide_eq_true
        (restore_force_safe_at_fresh_invocation off P start word hc hf hCanon hInt prio d o (hWord ho)))
    rw [hEq]
    exact ⟨fun h=>⟨hS,h⟩,fun h=>h.2⟩
  · have hR : ok c t=false := decide_eq_false hS
    cases j with
    | zero => exact (hNo trivial).elim
    | succ j =>
      simp only [restoreForcedTimed,hR,Bool.false_eq_true,if_false,Prod.snd,hS,false_and]

end
end JSP960.TrueFourCycle
