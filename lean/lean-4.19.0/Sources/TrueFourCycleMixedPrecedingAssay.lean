module

public import TrueFourCycleActualMixedScaffold
public import BookJointSurvivalExtraMarkedAssays
@[expose] public section

/-! A true mixed-clock history can acquire an authenticated, common-fuel
off-path assay from an actual invocation. The enclosing sweeps need not
be successful, nor use the same coordinate array. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem mixedTrace_action_in_source_job
    (P : Presentation O C g os) (k : ℕ) (Js : List (MixedJob O C V))
    {x : Action C O} (hx : x ∈ mixedTrace P k Js) :
    ∃ before J after, Js = before ++ J::after ∧ x ∈ mixedJobTrace P k J := by
  induction Js with
  | nil => simp [mixedTrace] at hx
  | cons J Js ih =>
    change x ∈ mixedJobTrace P k J ++ mixedTrace P k Js at hx
    rcases List.mem_append.mp hx with h | h
    · exact ⟨[],J,Js,rfl,h⟩
    · obtain ⟨u,K,v,hL,hM⟩ := ih h
      exact ⟨J::u,K,v,by simp [hL],hM⟩

theorem mixedTrace_common_fuel_preceding
    (P : Presentation O C g os) (k : ℕ) (Js : List (MixedJob O C V))
    (hRaw : ∀ J ∈ Js, ¬ RawReach J.get P.catalog P.next k J.root J.cutoff)
    {caller : C} {o : O} (hx : Action.invoke caller o ∈ mixedTrace P k Js) :
    ∃ before J after early gap late, Js = before ++ J::after ∧
      (timed J.get P.catalog P.next k caller (J.get o)).2 = true ∧
      mixedTrace P k Js =
        early ++ ((timed J.get P.catalog P.next k caller (J.get o)).1 ++
          (gap ++ Action.invoke caller o::late)) := by
  obtain ⟨u,J,v,hJs,hInv⟩ := mixedTrace_action_in_source_job P k Js hx
  have hMem : J ∈ Js := hJs.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨d,hd,l,m,n,hNo,hP,hBlock⟩ :=
    timed_preceding_block_and_local_raw_bound J.get P.catalog P.next k J.root J.cutoff
      (hRaw J hMem) hInv
  have hEq := timed_agrees_above_raw_bound J.get P.catalog P.next d d k caller (J.get o)
    le_rfl hd hNo
  rw [hEq] at hP hBlock
  refine ⟨u,J,v,mixedTrace P k u ++ l,m,n ++ mixedTrace P k v,hJs,hP,?_⟩
  rw [hJs,mixedTrace_append]
  change mixedTrace P k u ++ ((timed J.get P.catalog P.next k J.root J.cutoff).1 ++
    mixedTrace P k v) = _
  rw [hBlock]
  simp only [List.append_assoc,List.cons_append]

end
end JSP960.TrueFourCycle

