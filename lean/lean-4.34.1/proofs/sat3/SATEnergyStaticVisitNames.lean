module

public import SATEnergyNamedDecode
public import SATEnergyOccurrenceNames
public import Mathlib.Data.List.Basic
@[expose] public section

/-! Dynamic visit names agree with one static injective naming of the actually
read vertices. A clock bank will be restricted to those fixed geometry names. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

def visitNumber {V : Type} (old : List V) (o : V) : ℕ := old.idxOf o

theorem visitNumber_append_mem {V : Type} {old later : List V} {o : V} (h : o∈old) :
    visitNumber (old++later) o=visitNumber old o := by
  exact List.idxOf_append_of_mem h

theorem visitNumber_append_fresh {V : Type} {old later : List V} {o : V} (h : o∉old) :
    visitNumber (old++o::later) o=old.length := by
  unfold visitNumber
  rw [List.idxOf_append_of_notMem h,List.idxOf_cons_self,add_zero]

variable {X : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)

def namedPhysicalEdge (owners : List (MacroOwner n u p)) (e : MacroSocket n u×MacroSocket n u) :
    NamedMarkEdge X u :=
  ((visitNumber owners (macroOwnerOf v e.1),sideMark tape e.1),
    (visitNumber owners (macroOwnerOf v e.2),sideMark tape e.2))

theorem visitIndex_matches_append (old : List (MacroOwner n u p)) (a : MacroOwner n u p)
    (ha : a∉old) (idx : MacroOwner n u p → ℕ) (hidx : ∀ o∈old,idx o=visitNumber old o)
    (o : MacroOwner n u p) (ho : o∈old++[a]) :
    visitIndex idx a old.length o=visitNumber (old++[a]) o := by
  rcases List.mem_append.mp ho with ho|ho
  · have hne : o≠a := fun hh => ha (hh ▸ ho)
    simpa [visitIndex,hne,visitNumber_append_mem ho] using hidx o ho
  · have he := List.mem_singleton.mp ho
    subst o
    rw [visitNumber_append_fresh ha]
    simp [visitIndex]

theorem physicalNamedEdges_static {mate : MacroSocket n u → MacroSocket n u}
    {q q' : SocketQueue (MacroSocket n u) (MacroOwner n u p)} {tr : List (MacroSocket n u×MacroSocket n u)}
    (run : CleanReplay (macroOwnerOf v) (macroOwnerSockets v) mate q tr q')
    {pins : Finset (MacroSocket n u)} (valid : Valid (macroOwnerOf v) pins q)
    (old : List (MacroOwner n u p)) (seen : old.toFinset=q.owners)
    (idx : MacroOwner n u p → ℕ) (hidx : ∀ o∈old,idx o=visitNumber old o) :
    let edges := activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q tr
    let owners := old++edges.map (fun e => macroOwnerOf v e.2)
    physicalNamedEdges v tape q idx old.length tr =
      edges.map (namedPhysicalEdge v tape owners) := by
  induction run generalizing old pins idx with
  | nil q => simp [physicalNamedEdges,activeReadEdges]
  | idle h e later ih => simp [physicalNamedEdges,activeReadEdges,h]
  | @read q' tail owners s d tr fresh later ih =>
    let q := (⟨(s,d)::tail,owners⟩ : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    let y := mate s
    let a := macroOwnerOf v y
    let qt := stepQueue (macroOwnerOf v) (macroOwnerSockets v) q (s,y)
    have hqt : qt=appendFresh (macroOwnerOf v) (macroOwnerSockets v) ⟨tail,owners⟩ y d := by
      simp [qt,q,y,stepQueue,fresh]
    have hv := stepQueue_valid (macroOwnerOf v) (macroOwnerSockets v)
      (macroOwnerSockets_nodup v) (fun o e h => (macroOwnerSockets_mem_iff v o e).mp h) valid (s,y)
    change Valid (macroOwnerOf v) _ qt at hv
    rw [hqt] at hv
    change old.toFinset=owners at seen
    have ha : a∉old := by
      intro h
      apply fresh
      change a∈owners
      rw [← seen]
      exact List.mem_toFinset.mpr h
    have hs : macroOwnerOf v s∈old := by
      apply List.mem_toFinset.mp
      rw [seen]
      exact (fresh_head (macroOwnerOf v) valid rfl).2
    have hb : (old++[a]).toFinset=(appendFresh (macroOwnerOf v) (macroOwnerSockets v) ⟨tail,owners⟩ y d).owners := by
      ext z
      simp [List.toFinset_append,seen,appendFresh,a,or_comm]
    have hnext := ih hv (old++[a]) hb (visitIndex idx a old.length)
      (visitIndex_matches_append old a ha idx hidx)
    dsimp only at hnext
    rw [← hqt] at hnext
    simp only [List.length_append,List.length_singleton] at hnext
    let ed := activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) qt tr
    let names := old++a::(ed.map (fun e => macroOwnerOf v e.2))
    have hnames : names=(old++[a])++ed.map (fun e => macroOwnerOf v e.2) := by simp [names]
    have hsrc : idx (macroOwnerOf v s)=visitNumber names (macroOwnerOf v s) :=
      (hidx _ hs).trans (visitNumber_append_mem hs).symm
    have hd : visitNumber names a=old.length := visitNumber_append_fresh ha
    change physicalNamedEdges v tape q idx old.length ((s,y)::tr) =
      (activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q ((s,y)::tr)).map
        (namedPhysicalEdge v tape
          (old++(activeReadEdges (macroOwnerOf v) (macroOwnerSockets v) q ((s,y)::tr)).map
            (fun e => macroOwnerOf v e.2)))
    simp only [physicalNamedEdges,activeReadEdges,q,List.cons_ne_nil,ite_false,List.map_cons]
    change ((idx (macroOwnerOf v s),sideMark tape s),(old.length,sideMark tape y))::
       physicalNamedEdges v tape qt (visitIndex idx a old.length) (old.length+1) tr =
      namedPhysicalEdge v tape names (s,y)::ed.map (namedPhysicalEdge v tape names)
    rw [hnext]
    exact congrArg₂ List.cons (by rw [namedPhysicalEdge,hsrc,hd])
      (congrArg (fun ns => ed.map (namedPhysicalEdge v tape ns)) hnames.symm)
 
#print axioms physicalNamedEdges_static
end Response.SATModel.EnergyBridge
