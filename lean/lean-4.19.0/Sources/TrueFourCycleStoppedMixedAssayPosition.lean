module

public import TrueFourCycleStoppedMixedBirthIndex
@[expose] public section

/-! Recover the actual preceding assay prefix of a retained invocation.
The job-local unique-position proof is used only after the true source
job and enrollment have been identified in the stopped mixed history. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

private theorem unique_same_action_prefix {A : Type*} {a : A} {xs p q r s : List A}
    (hN : xs.Nodup) (hP : xs = p++a::r) (hQ : xs = q++a::s) : p = q := by
  have hP' : p++[a] <+: xs := ⟨r,by simpa only [List.append_assoc,List.singleton_append] using hP.symm⟩
  have hQ' : q++[a] <+: xs := ⟨s,by simpa only [List.append_assoc,List.singleton_append] using hQ.symm⟩
  have hPQ : p++[a] <+: q++[a] :=
    prefix_through_unique_event (hP ▸ hN) (hP ▸ hQ') (List.mem_append_right _ List.mem_cons_self)
  have hQP : q++[a] <+: p++[a] :=
    prefix_through_unique_event (hQ ▸ hN) (hQ ▸ hP') (List.mem_append_right _ List.mem_cons_self)
  exact List.append_cancel_right (hPQ.eq_of_length_le hQP.length_le)

theorem actual_stopped_source_assay_at_split
    (P : Presentation O C g os) (D : ℕ) (J : MixedJob O C V)
    (hRaw : ¬ RawReach J.get P.catalog P.next D J.root J.cutoff)
    (hN : (mixedJobTrace P D J).Nodup)
    {before after : List (Action C O)} {c : C} {o : O}
    (h : mixedJobTrace P D J = before ++ Action.invoke c o::after) :
    (timed J.get P.catalog P.next D c (J.get o)).2 = true ∧
      ∃ early gap, before = early ++ ((timed J.get P.catalog P.next D c (J.get o)).1 ++ gap) := by
  have hInv : Action.invoke c o ∈ mixedJobTrace P D J :=
    h.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨d,hd,l,m,n,hNo,hPass,hSplit⟩ :=
    timed_preceding_block_and_local_raw_bound J.get P.catalog P.next D J.root J.cutoff hRaw hInv
  have hEq := timed_agrees_above_raw_bound J.get P.catalog P.next d d D c
    (J.get o) le_rfl hd hNo
  rw [hEq] at hPass hSplit
  refine ⟨hPass,l,m,unique_same_action_prefix (s := n) hN h ?_⟩
  simpa only [List.append_assoc,mixedJobTrace] using hSplit

end
end JSP960.TrueFourCycle
