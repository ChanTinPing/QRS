module

public import SATEnergyActualQueueCoverage
@[expose] public section

/-! The names of the genuine visited vertices are all distinct, before any labels
are exposed. Idle padding does not produce an extra physical vertex address. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.SocketQueue

variable {S V : Type} (owner : S → V) (ports : V → List S)

def activeReadEdges : SocketQueue S V → List (S×S) → List (S×S)
  | _,[] => []
  | q,e::tr =>
      if q.todo=[] then [] else e::activeReadEdges (stepQueue owner ports q e) tr

theorem CleanReplay.activeTargets_new {mate : S → S}
    {q q' : SocketQueue S V} {tr : List (S×S)}
    (h : CleanReplay owner ports mate q tr q') :
    let ys := (activeReadEdges owner ports q tr).map (fun e => owner e.2)
    ys.Nodup ∧ ∀ y∈ys,y∉q.owners := by
  induction h with
  | nil q => simp [activeReadEdges]
  | idle h a later ih => simp [activeReadEdges,h]
  | @read q' tail seen x d tr fresh later ih =>
    dsimp only at ih ⊢
    rw [activeReadEdges,ite_eq_right (List.cons_ne_nil _ _),List.map_cons]
    have he : stepQueue owner ports ⟨(x,d)::tail,seen⟩ (x,mate x) =
        appendFresh owner ports ⟨tail,seen⟩ (mate x) d := by
      simp [stepQueue,fresh]
    rw [he]
    refine ⟨List.nodup_cons.mpr ⟨?_,ih.1⟩,?_⟩
    · intro hmem
      exact (ih.2 _ hmem) (Finset.mem_insert_self _ _)
    · intro y hy
      rcases List.mem_cons.mp hy with hy|hy
      · simpa only [hy] using fresh
      · intro hseen
        exact (ih.2 y hy) (Finset.mem_insert_of_mem hseen)

theorem CleanReplay.root_visit_names_nodup {mate : S → S} {q q' : SocketQueue S V}
    {tr : List (S×S)} (h : CleanReplay owner ports mate q tr q') (r : V) (hr : r∈q.owners) :
    (r::(activeReadEdges owner ports q tr).map (fun e => owner e.2)).Nodup := by
  have hh := h.activeTargets_new owner ports
  exact List.nodup_cons.mpr ⟨fun hm => hh.2 r hm hr,hh.1⟩

variable {A : Type} {rev : A → A} {col : S → A}

theorem actual_root_visit_names_nodup (q : SocketQueue S V) (dummy : S)
    (P : Pairing rev col) (L : ℕ) (good : LiteralNoAbort owner ports q dummy P L)
    (r : V) (hr : r∈q.owners) :
    let next := scheduledSource owner ports q dummy
    let tr := mateTrace P next L
    (r::(activeReadEdges owner ports q tr).map (fun e => owner e.2)).Nodup :=
  (actualCleanReplay owner ports q dummy P L good).root_visit_names_nodup owner ports r hr

#print axioms CleanReplay.activeTargets_new
#print axioms actual_root_visit_names_nodup
end Response.SATModel.EnergyBridge.SocketQueue
