module

public import TrueFourCycleChronologicalFutureParent
public import TrueFourCycleTrueInvokeCallerData
@[expose] public section

/-! In an exhaustive literal scan, genuine invocation proves that all
outer focus resources are still live just before the selected clock.
Consequently the child Boolean is exactly acceptance of that physical
triangle. This fails for an eager read with no invocation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
noncomputable section
variable {O C V : Type*} [LinearOrder V]

set_option maxHeartbeats 1150000 in
theorem chronological_acceptance_iff_child_of_actual_invoke
    {g : Graph} {os : List Offer} (P : Presentation O C g os) (hg : g.Nodup)
    (prio : Offer→V) (hSort : os.Pairwise (fun U T => prio U<prio T))
    (k : ℕ) (root : C) (t : V)
    (hNo : ¬RawReach (prio ∘ P.kind) P.catalog P.next k root t)
    (c : C) (o : O) (hCat : o∈P.catalog c)
    (hInvoke : Action.invoke c o∈(timed (prio ∘ P.kind) P.catalog P.next k root t).1)
    (hParentTime : ∀ T,(P.data c).parent=some T → prio (P.kind o)≤prio T) :
    accepted g os (P.kind o) ↔
      (timed (prio ∘ P.kind) P.catalog P.next k (P.next o) (prio (P.kind o))).2=true := by
  let get : O→V := prio ∘ P.kind
  let s := get o
  obtain ⟨j,hj,_,_,_,hOuterRaw,hOuterPass,_⟩ :=
    timed_preceding_block_and_local_raw_bound get P.catalog P.next k root t hNo hInvoke
  have hOuter : focusAlive g os prio (P.data c).focus s :=
    (timed_actual_with_future_parent P hg prio hSort j c s hOuterRaw hParentTime).mp hOuterPass
  have hInnerNo := (timed_actual_invoked_child_common_fuel_support get P.catalog P.next k root t
    hNo c o hInvoke).1
  have hInnerParent (T : Offer) (h : (P.data (P.next o)).parent=some T) : prio T=s := by
    rw [P.childParent c o hCat] at h
    rw [←Option.some.inj h]
    rfl
  have hChild := timed_actual_of_exhaustion P hg prio hSort k (P.next o) s hInnerNo hInnerParent
  rw [P.childFocus c o hCat] at hChild
  change accepted g os (P.kind o) ↔ (timed get P.catalog P.next k (P.next o) s).2=true
  rw [hChild,accepted_iff_before prio g os hSort (P.sound c o hCat).1]
  constructor
  · intro h e he
    apply (eligible_iff_edges.mp h) e
    exact List.mem_toFinset.mp (Finset.mem_sdiff.mp he).1
  · intro h
    apply eligible_iff_edges.mpr
    intro e he
    by_cases hh : e∈(P.data c).focus
    · exact hOuter e hh
    · exact h e (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he,hh⟩)

end
end JSP960.TrueFourCycle
