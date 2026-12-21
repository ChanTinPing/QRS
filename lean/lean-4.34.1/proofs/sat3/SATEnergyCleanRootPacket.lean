module

public import SATEnergyNominalRootStart
public import SATEnergyPacketHardRead
public import SATEnergyNominalNoAbort
@[expose] public section

/-! Start the canonical packet from the real root word and its local clause
index. On a nonaborting transcript it decodes exactly the actual named edges;
each address needed by that packet is at most the transcript length. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {X A : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)
variable {rev : A → A} {col : MacroSocket n u → A}

def rootNamedPacket (x : X) (j : Fin u) (d : ℕ) (report : List (NominalEvent X u)) :=
  decodeNamedEdges v ((nominalClauseRoot x j d).map fun z => (0,z)) 1 report

theorem activeReadEdges_length_le {S V : Type} (owner : S → V) (ports : V → List S)
    (q : SocketQueue S V) (tr : List (S×S)) :
    (activeReadEdges owner ports q tr).length≤tr.length := by
  induction tr generalizing q with
  | nil => simp [activeReadEdges]
  | cons e l ih =>
    by_cases h : q.todo=[]
    · simp [activeReadEdges,h]
    · simp only [activeReadEdges,h,ite_false,List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem cleanRootPacket_exact (i : Fin n) (j : Fin u) (d L : ℕ) (dummy : MacroSocket n u)
    (P : Pairing rev col) :
    let q := macroClauseRoot v i j d
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let tr := mateTrace P next L
    let report := physicalNominalReport v tape q tr
    let edges := activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q tr
    let root : MacroOwner n u p := (i,Sum.inl j)
    let names := [root]++edges.map (macroOwnerOf v ∘ Prod.snd)
    NominalEvent.abort∉report →
      rootNamedPacket v (tape i) j d report=edges.map (namedPhysicalEdge v tape names) ∧
      (∀ e∈edges,e.2=P.mate e.1 ∧ ¬P.Hole e.1) ∧
      (∀ e∈edges,macroOwnerOf v e.1∈names ∧ macroOwnerOf v e.2∈names) ∧
      visitNumber names root=0 ∧ names.length≤L+1 := by
  let q := macroClauseRoot v i j d
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  let tr := mateTrace P next L
  let report := physicalNominalReport v tape q tr
  let edges := activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q tr
  let root : MacroOwner n u p := (i,Sum.inl j)
  let names := [root]++edges.map (macroOwnerOf v ∘ Prod.snd)
  dsimp only
  intro ok
  have hq := macroClauseRoot_valid v i j d
  have hg := noAbort_of_report v tape q hq dummy P L ok
  have run := actualCleanReplay (macroOwnerOf v) (macroOwnerSockets v) q dummy P L hg
  have howner (o : MacroOwner n u p) (s : MacroSocket n u) (h : s∈macroOwnerSockets v o) :
      macroOwnerOf v s=o := (macroOwnerSockets_mem_iff v o s).mp h
  let key := fun _ : MacroOwner n u p => 0
  have hR : [root].toFinset=q.owners := by simp [q,root,macroClauseRoot]
  have hkey : ∀ o∈[root],key o=visitNumber [root] o := by
    intro o ho
    obtain rfl := List.mem_singleton.mp ho
    simp [key,visitNumber]
  have hx := physicalNamedEdges_decode v tape run hq key 1
  have hy := physicalNamedEdges_static v tape run hq [root] hR key hkey
  have hInitial : namedMarkQueue v tape key q.todo =
      (nominalClauseRoot (tape i) j d).map fun z => (0,z) := by
    change q.todo.map (fun e => (0,(sideMark tape e.1,e.2))) = _
    rw [← markQueue_macroClauseRoot v tape i j d]
    simp [markQueue,q,List.map_map,Function.comp_def]
  have hlen : names.length≤L+1 := by
    have h := activeReadEdges_length_le (macroOwnerOf v) (macroOwnerSockets v) q tr
    rw [show tr.length=L from mateTrace_length P next L] at h
    simpa only [names,List.length_append,List.length_singleton,List.length_map,add_comm] using
      Nat.add_le_add_right h 1
  refine ⟨?_,run.active_edge_filled (macroOwnerOf v) (macroOwnerSockets v) P (macroOwnerSockets_nodup v) howner hq,
    run.active_end_names (macroOwnerOf v) (macroOwnerSockets v) (macroOwnerSockets_nodup v) howner hq [root] hR,
    ?_,hlen⟩
  · change decodeNamedEdges v _ 1 report = _
    rw [← hInitial]
    exact hx.symm.trans hy
  · simp [visitNumber]

#print axioms activeReadEdges_length_le
#print axioms cleanRootPacket_exact
end Response.SATModel.EnergyBridge