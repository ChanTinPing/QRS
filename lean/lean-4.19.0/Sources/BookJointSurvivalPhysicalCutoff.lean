module

public import BookJointSurvivalOutsideTypes
@[expose] public section

/-! The physical common tape fixes the cutoff of every nonroot caller.
Choosing a positive child certifies a strict priority inequality
against that caller's *actual* omitted parent clock. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual InvocationProgram

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

def actualCut (prio : Offer → V) (rootTime : V) (c : C) : V :=
  ((P.data c).parent.map prio).getD rootTime

omit [LinearOrder V] in
theorem actualCut_next (prio : Offer → V) (rootTime : V) {c : C} {o : O}
    (ho : o ∈ P.catalog c) : actualCut P prio rootTime (P.next o) = prio (P.kind o) := by
  rw [actualCut,P.childParent c o ho]
  rfl

theorem timedBatch_invocation_cut
    (prio : Offer → V) (rootTime : V)
    (c : C) (t : V) (ht : t = actualCut P prio rootTime c) (ls : List (O×V))
    (hValue : ∀ p ∈ ls, p.2 = prio (P.kind p.1))
    (rc : O → V → List (Action C O) × Bool)
    (hRec : ∀ p ∈ ls, ∀ d z, Action.invoke d z ∈ (rc p.1 p.2).1 →
      prio (P.kind z) < actualCut P prio rootTime d) :
    ∀ d z, Action.invoke d z ∈ (timedBatch rc c t ls).1 →
      prio (P.kind z) < actualCut P prio rootTime d := by
  induction ls with
  | nil => simp [timedBatch]
  | cons p ls ih =>
    rcases p with ⟨o,v⟩
    have hV := fun p hp => hValue p (List.mem_cons_of_mem _ hp)
    have hC := fun p hp => hRec p (List.mem_cons_of_mem _ hp)
    have hNow : v = prio (P.kind o) := hValue (o,v) List.mem_cons_self
    have hLocal {d z} (he : Action.invoke d z = Action.invoke c o) (hv : v < t) :
        prio (P.kind z) < actualCut P prio rootTime d := by
      obtain ⟨rfl,rfl⟩ := Action.invoke.inj he
      simpa only [← hNow,← ht] using hv
    intro d z hm
    by_cases hv : v < t
    · cases hb : (rc o v).2
      · simp only [timedBatch,hv,ite_true,hb,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append] at hm
        rcases hm with h | h | h
        · exact hLocal h hv
        · exact hRec (o,v) List.mem_cons_self d z h
        · exact ih hV hC d z h
      · simp only [timedBatch,hv,ite_true,hb,List.mem_cons] at hm
        exact hm.elim (fun h => hLocal h hv) (hRec (o,v) List.mem_cons_self d z)
    · exact ih hV hC d z (by simpa only [timedBatch,hv,ite_false] using hm)

theorem timed_invocation_cut
    (prio : Offer → V) (rootTime : V) (fuel : ℕ) (c : C) (t : V)
    (ht : t = actualCut P prio rootTime c) :
    ∀ d z, Action.invoke d z ∈ (timed (prio ∘ P.kind) P.catalog P.next fuel c t).1 →
      prio (P.kind z) < actualCut P prio rootTime d := by
  induction fuel generalizing c t with
  | zero => simp [timed]
  | succ j ih =>
    let rc := fun o v => timed (prio ∘ P.kind) P.catalog P.next j (P.next o) v
    let ord := ordered (prio ∘ P.kind) (P.catalog c)
    have hVal (p : O×V) (hp : p ∈ ord) : p.2 = prio (P.kind p.1) := by
      have hPerm : ord.Perm ((P.catalog c).map fun o => (o,prio (P.kind o))) :=
        List.mergeSort_perm _ _
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mp hp)
      rfl
    have hSub : ∀ p ∈ ord, ∀ d z, Action.invoke d z ∈ (rc p.1 p.2).1 →
        prio (P.kind z) < actualCut P prio rootTime d := by
      intro p hp
      apply ih
      rw [actualCut_next P prio rootTime (fst_mem_of_ordered hp)]
      exact hVal p hp
    intro d z hm
    change Action.invoke d z ∈ (P.catalog c).map (Action.read c) ++
      (timedBatch rc c t ord).1 at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨o,_,he⟩ := List.mem_map.mp hm
      cases he
    · exact timedBatch_invocation_cut P prio rootTime c t ht ord hVal rc hSub d z hm

theorem timedBook_invocation_cut
    (prio : Offer → V) (rootTime : V) (fuel : ℕ) (cs : List C)
    (hRoots : ∀ c ∈ cs, (P.data c).parent = none) :
    ∀ d z, Action.invoke d z ∈ (timedBook (prio ∘ P.kind) P.catalog P.next fuel rootTime cs).1 →
      prio (P.kind z) < actualCut P prio rootTime d := by
  intro d z hm
  obtain ⟨c,hc,hm'⟩ := timedBook_action_source _ _ _ _ _ _ hm
  exact timed_invocation_cut P prio rootTime fuel c rootTime
    (by simp [actualCut,hRoots c hc]) d z hm'

end JSP960.BookJointSurvival.Timeline
