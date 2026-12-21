module

public import TrueFourCycleBackwardChildDisagreement
public import BookJointSurvivalChronologicalScan
@[expose] public section

/-! At an earlier cutoff, a genuine outer caller still omits its
later parent. Keeping that omission cannot remove any eligible
earlier triangle. Thus exact chronological replay applies to the
successful prefix of an actual winning call. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
noncomputable section
variable {O C V : Type*} [LinearOrder V]

theorem focus_recurrence_future_parent (prio : Offer→V) (g : Graph) (hg : g.Nodup)
    (os : List Offer) (hs : os.Pairwise (fun U T => prio U<prio T))
    (focus : Finset Edge) (hf : ∀ e∈focus,e∈g)
    (parent : Option Offer) (t : V) (hparent : ∀ T,parent=some T → t≤prio T) :
    focusAlive g os prio focus t ↔
      ∀ T∈os,ChronologicalScan.candidate focus parent T → prio T<t →
        ¬focusAlive g os prio (T.edges.toFinset\focus) (prio T) := by
  rw [ChronologicalScan.focus_recurrence prio g hg os hs focus hf none t (by simp)]
  constructor
  · intro h T ht hC hLt
    exact h T ht ⟨Option.some_ne_none _,hC.2⟩ hLt
  · intro h T ht hC hLt
    apply h T ht _ hLt
    exact ⟨fun hp => (not_lt_of_ge (hparent T hp.symm)) hLt,hC.2⟩

set_option maxHeartbeats 1000000 in
theorem timed_actual_with_future_parent
    {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (hg : g.Nodup) (prio : Offer→V)
    (hs : os.Pairwise (fun U T => prio U<prio T)) (fuel : ℕ) (c : C) (t : V)
    (hNo : ¬ RawReach (prio ∘ P.kind) P.catalog P.next fuel c t)
    (hpar : ∀ T,(P.data c).parent=some T → t≤prio T) :
    (timed (prio ∘ P.kind) P.catalog P.next fuel c t).2=true ↔
      focusAlive g os prio (P.data c).focus t := by
  cases fuel with
  | zero => exact (hNo trivial).elim
  | succ k =>
    rw [show (timed (prio ∘ P.kind) P.catalog P.next (k+1) c t).2 =
      ((scanner (P.catalog ∘ P.next) (k+1) t (P.catalog c)).run (prio ∘ P.kind)).2
      from congrArg Prod.snd (timed_reads (prio ∘ P.kind) P.catalog P.next (k+1) c t)]
    rw [scanner_succ_survives_iff,
      focus_recurrence_future_parent prio g hg os hs _ (P.focusInHost c) _ _ hpar]
    have hchild (o : O) (ho : o∈P.catalog c) (ht : prio (P.kind o)<t) :
        ((scanner (P.catalog ∘ P.next) k (prio (P.kind o))
          (P.catalog (P.next o))).run (prio ∘ P.kind)).2=false ↔
          ¬focusAlive g os prio ((P.kind o).edges.toFinset\(P.data c).focus)
            (prio (P.kind o)) := by
      have hp : ∀ T,(P.data (P.next o)).parent=some T → prio T=prio (P.kind o) := by
        intro T hh
        rw [P.childParent c o ho] at hh
        obtain rfl := Option.some.inj hh
        rfl
      have htail := timed_actual_of_exhaustion P hg prio hs k (P.next o)
        (prio (P.kind o)) (fun h => hNo ⟨o,ho,ht,h⟩) hp
      rw [P.childFocus c o ho] at htail
      rw [show (timed (prio ∘ P.kind) P.catalog P.next k (P.next o) (prio (P.kind o))).2 =
        ((scanner (P.catalog ∘ P.next) k (prio (P.kind o))
          (P.catalog (P.next o))).run (prio ∘ P.kind)).2 from congrArg Prod.snd
            (timed_reads (prio ∘ P.kind) P.catalog P.next k (P.next o) (prio (P.kind o)))] at htail
      simpa only [← Bool.eq_false_iff] using htail.not
    constructor
    · intro h T hT hc hlt
      obtain ⟨o,ho,rfl⟩ := P.complete c T hT hc
      exact (hchild o ho hlt).mp (h o ho hlt)
    · intro h o ho hlt
      obtain ⟨hm,hc⟩ := P.sound c o ho
      exact (hchild o ho hlt).mpr (h (P.kind o) hm hc hlt)

end
end JSP960.TrueFourCycle
