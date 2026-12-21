module

public import TrueFourCycleHigherOffReplicaJobs
public import TrueFourCyclePhysicalPivot
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
open scoped Classical
noncomputable section

theorem higher_off_timed_singleton_is_masked_scan
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (hg : g.Nodup) (prio : Offer→ℝ) (ord : List Offer)
    (hOrd : ord.Perm os) (hs : ord.Pairwise (fun U T => prio U < prio T))
    (hUnit : ∀ U∈ord, prio U < 1) (k : ℕ) (c : C) (e : Edge)
    (hNo : ¬ RawReach (prio ∘ P.kind) P.catalog P.next k c 1)
    (hParent : (P.data c).parent=none) (hFocus : (P.data c).focus={e}) :
    (timed (prio ∘ P.kind) P.catalog P.next k c 1).2=true ↔ e∈(scan g ord).1 := by
  let Q : Presentation O C g ord :=
    { P with
      sound := fun c o ho => ⟨hOrd.symm.mem_iff.mp (P.sound c o ho).1, (P.sound c o ho).2⟩
      complete := fun c T hT => P.complete c T (hOrd.mem_iff.mp hT) }
  have hp : ∀ T, (Q.data c).parent = some T → prio T = 1 := by
    change ∀ T, (P.data c).parent = some T → prio T = 1
    simp [hParent]
  have hAlive : (timed (prio ∘ P.kind) P.catalog P.next k c 1).2=true ↔
      focusAlive g ord prio (P.data c).focus 1 :=
    timed_actual_of_exhaustion Q hg prio hs k c 1 hNo hp
  have hPrior : prior prio 1 ord=ord := by
    unfold ChronologicalScan.prior
    exact List.filter_eq_self.mpr (fun U hU => decide_eq_true (hUnit U hU))
  rw [hAlive,hFocus]
  simp [ChronologicalScan.focusAlive,ChronologicalScan.untouched,hPrior]

#print axioms higher_off_timed_singleton_is_masked_scan
end
end JSP960.TrueFourCycle
