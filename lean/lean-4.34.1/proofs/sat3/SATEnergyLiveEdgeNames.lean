module

public import SATEnergyStaticVisitNames
@[expose] public section

/-! Every physical source and target in the clean live window has a fixed
visit number. These are precisely geometry choices, before any private label. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {S V : Type} (owner : S → V) (ports : V → List S)

theorem SocketQueue.CleanReplay.active_end_names {mate : S → S}
    {q q' : SocketQueue S V} {tr : List (S×S)}
    (run : CleanReplay owner ports mate q tr q')
    (hNames : ∀ v,(ports v).Nodup) (hOwner : ∀ v p,p∈ports v → owner p=v)
    {pins : Finset S} (valid : Valid owner pins q)
    (old : List V) (seen : old.toFinset=q.owners) :
    let edges := activeReadEdges owner ports q tr
    let names := old++edges.map (fun e => owner e.2)
    ∀ e∈edges,owner e.1∈names ∧ owner e.2∈names := by
  induction run generalizing old pins with
  | nil q => simp [activeReadEdges]
  | idle h e later ih => simp [activeReadEdges,h]
  | @read q' tail owners s d tr fresh later ih =>
    let q := (⟨(s,d)::tail,owners⟩ : SocketQueue S V)
    let y := mate s
    let qt := stepQueue owner ports q (s,y)
    have hqt : qt=appendFresh owner ports ⟨tail,owners⟩ y d := by
      simp [qt,q,y,stepQueue,fresh]
    have hv := stepQueue_valid owner ports hNames hOwner valid (s,y)
    change Valid owner _ qt at hv
    rw [hqt] at hv
    change old.toFinset=owners at seen
    have hn : (old++[owner y]).toFinset=(appendFresh owner ports ⟨tail,owners⟩ y d).owners := by
      ext z
      simp [List.toFinset_append,seen,appendFresh]
    have ih' := ih hv (old++[owner y]) hn
    dsimp only at ih'
    rw [← hqt] at ih'
    dsimp only
    rw [activeReadEdges,ite_eq_right (List.cons_ne_nil _ _)]
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · refine ⟨List.mem_append_left _ ?_,List.mem_append_right _ (List.mem_cons_self)⟩
      apply List.mem_toFinset.mp
      rw [seen]
      exact (fresh_head owner valid rfl).2
    · simpa only [List.append_assoc,List.singleton_append,List.map_cons] using ih' e he

theorem visitNumber_inj_on {V : Type} (l : List V) :
    Set.InjOn (visitNumber l) {o | o∈l} := by
  intro a ha b hb h
  exact (List.idxOf_inj ha).mp h

theorem SocketQueue.CleanReplay.active_edge_filled {A : Type} {rev : A → A} {col : S → A}
    (P : Pairing rev col) {q q' : SocketQueue S V} {tr : List (S×S)}
    (run : CleanReplay owner ports P.mate q tr q')
    (hNames : ∀ v,(ports v).Nodup) (hOwner : ∀ v p,p∈ports v → owner p=v)
    {pins : Finset S} (valid : Valid owner pins q) :
    ∀ e∈activeReadEdges owner ports q tr, e.2=P.mate e.1 ∧ ¬ P.Hole e.1 := by
  induction run generalizing pins with
  | nil q => simp [activeReadEdges]
  | idle h e later ih => simp [activeReadEdges,h]
  | @read q' tail owners s d tr fresh later ih =>
    let q := (⟨(s,d)::tail,owners⟩ : SocketQueue S V)
    let qt := stepQueue owner ports q (s,P.mate s)
    have hqt : qt=appendFresh owner ports ⟨tail,owners⟩ (P.mate s) d := by
      simp [qt,q,stepQueue,fresh]
    have hv := stepQueue_valid owner ports hNames hOwner valid (s,P.mate s)
    change Valid owner _ qt at hv
    rw [hqt] at hv
    have h := ih hv
    rw [← hqt] at h
    rw [activeReadEdges,ite_eq_right (List.cons_ne_nil _ _)]
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · refine ⟨rfl,fun hh => fresh ?_⟩
      rw [P.mate_hole hh]
      exact (fresh_head owner valid rfl).2
    · exact h e he

#print axioms SocketQueue.CleanReplay.active_end_names
#print axioms SocketQueue.CleanReplay.active_edge_filled
#print axioms visitNumber_inj_on
end Response.SATModel.EnergyBridge
