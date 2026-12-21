module

public import SATEnergyOccurrenceNames
@[expose] public section

/-! The drained clean active replay covers the whole nonbacktracking window.
Coverage ignores the arbitrary padded source even if its mate is a genuine port. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.SocketQueue

variable {S V : Type} (owner : S → V) (ports : V → List S)

theorem CleanReplay.active_covers_of_empty {mate : S → S} {q q' : SocketQueue S V} {tr : List (S×S)}
    (walk : CleanReplay owner ports mate q tr q') (done : q'.todo=[]) :
    ∀ e∈q.todo,portCovered owner ports mate (activeReadEdges owner ports q tr) e.2 e.1 := by
  induction walk with
  | nil q =>
    intro e he
    rw [done] at he
    cases he
  | idle h a later ih =>
    intro e he
    rw [h] at he
    cases he
  | @read q' tail seen x d tr fresh later ih =>
    rintro ⟨y,j⟩ he
    change (y,j)∈(x,d)::tail at he
    rw [activeReadEdges,ite_eq_right (List.cons_ne_nil _ _)]
    have hs : stepQueue owner ports ⟨(x,d)::tail,seen⟩ (x,mate x) =
        appendFresh owner ports ⟨tail,seen⟩ (mate x) d := by
      simp [stepQueue,fresh]
    rw [hs]
    rcases List.mem_cons.mp he with he | he
    · cases he
      cases d with
      | zero => exact List.mem_cons_self
      | succ d =>
        refine ⟨List.mem_cons_self,fun p hp hn => ?_⟩
        apply portCovered_prepend
        apply ih done (p,d)
        change (p,d)∈tail++children owner ports (mate x) (d+1)
        apply List.mem_append_right
        rw [children,ite_eq_right (Nat.succ_ne_zero d)]
        exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true_eq.mpr hn⟩,by simp⟩
    · apply portCovered_prepend
      exact ih done (y,j) (List.mem_append_left _ he)

variable {A : Type} {rev : A → A} {col : S → A}

theorem actual_drained_active_coverage (D : ℕ) (hD : ∀ v,(ports v).length≤D)
    (q : SocketQueue S V) (dummy : S) (P : Pairing rev col) {L : ℕ}
    (hL : queuePotential D q≤L) (good : LiteralNoAbort owner ports q dummy P L) :
    let next := scheduledSource owner ports q dummy
    let tr := mateTrace P next L
    ∀ e∈q.todo, portCovered owner ports P.mate (activeReadEdges owner ports q tr) e.2 e.1 := by
  let next := scheduledSource owner ports q dummy
  have de := actualQueue_drains owner ports D hD q dummy P
  have hg : ∀ m, (physicalQueue owner ports q (mateTrace P next (queuePotential D q+m))).todo=[] := by
    intro m
    induction m with
    | zero => exact de
    | succ m ih =>
      rw [show queuePotential D q+(m+1)=queuePotential D q+m+1 by omega,mateTrace]
      unfold physicalQueue
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      change (stepQueue owner ports (physicalQueue owner ports q (mateTrace P next (queuePotential D q+m))) _).todo=[]
      simp [stepQueue,ih,stopped]
  have hd : (physicalQueue owner ports q (mateTrace P next L)).todo=[] := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hL
    simpa only [hm] using hg m
  exact (actualCleanReplay owner ports q dummy P L good).active_covers_of_empty owner ports hd

#print axioms CleanReplay.active_covers_of_empty
#print axioms actual_drained_active_coverage
end Response.SATModel.EnergyBridge.SocketQueue
