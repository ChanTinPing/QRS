module

public import SATEnergyNamedMarkQueue
public import SATEnergyNominalActualEvent
@[expose] public section

/-! The named finite edge list can be recovered from the anonymous marked events.
Vertex names are visit ordinals. Equal macro words are not collapsed. Losing
branches are handled elsewhere; this exact decoder is for the clean window. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

abbrev NamedMarkEdge (X : Type) (u : ℕ) := (ℕ×SideMark X u) × (ℕ×SideMark X u)

variable {X : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)

def decodeNamedEdges : List (ℕ×(SideMark X u×ℕ)) → ℕ →
    List (NominalEvent X u) → List (NamedMarkEdge X u)
  | (k,s,d)::tail,m,.got z::later =>
      ((k,s),(m,z))::decodeNamedEdges (tail++(nominalChildren v z d).map (fun z => (m,z))) (m+1) later
  | _,_,_ => []

def physicalEventList : SocketQueue (MacroSocket n u) (MacroOwner n u p) →
    List (MacroSocket n u×MacroSocket n u) → List (NominalEvent X u)
  | _,[] => []
  | q,e::tr => actualNominalEvent v tape q e ::
    physicalEventList (stepQueue (macroOwnerOf v) (macroOwnerSockets v) q e) tr

def physicalNamedEdges : SocketQueue (MacroSocket n u) (MacroOwner n u p) →
    (MacroOwner n u p → ℕ) → ℕ → List (MacroSocket n u×MacroSocket n u) → List (NamedMarkEdge X u)
  | _,_,_,[] => []
  | q,idx,k,e::tr => if q.todo=[] then [] else
    ((idx (macroOwnerOf v e.1),sideMark tape e.1),(k,sideMark tape e.2))::
    physicalNamedEdges (stepQueue (macroOwnerOf v) (macroOwnerSockets v) q e)
      (visitIndex idx (macroOwnerOf v e.2) k) (k+1) tr

theorem physicalEventList_eq_nominalReport (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (init : List (NominalEvent X u)) (tr : List (MacroSocket n u×MacroSocket n u)) :
    init++physicalEventList v tape q tr =
      (tr.foldl (physicalMarkReportStep v tape) (q,init)).2 := by
  induction tr generalizing q init with
  | nil => simp [physicalEventList]
  | cons e tr ih =>
    simp only [physicalEventList,List.foldl_cons,physicalMarkReportStep]
    rw [← ih,List.append_assoc,List.singleton_append]

theorem physicalNamedEdges_decode {mate : MacroSocket n u → MacroSocket n u}
    {q q' : SocketQueue (MacroSocket n u) (MacroOwner n u p)}
    {tr : List (MacroSocket n u×MacroSocket n u)}
    (run : CleanReplay (macroOwnerOf v) (macroOwnerSockets v) mate q tr q')
    {pins : Finset (MacroSocket n u)} (valid : Valid (macroOwnerOf v) pins q)
    (idx : MacroOwner n u p → ℕ) (k : ℕ) :
    physicalNamedEdges v tape q idx k tr =
      decodeNamedEdges v (namedMarkQueue v tape idx q.todo) k (physicalNominalReport v tape q tr) := by
  have eq : physicalNominalReport v tape q tr=physicalEventList v tape q tr := by
    simpa only [physicalNominalReport,List.nil_append] using
      (physicalEventList_eq_nominalReport v tape q [] tr).symm
  rw [eq]
  clear eq
  induction run generalizing pins idx k with
  | nil q => cases hq : q.todo <;> simp [physicalNamedEdges,physicalEventList,namedMarkQueue,decodeNamedEdges]
  | idle h e later ih => simp [physicalNamedEdges,physicalEventList,namedMarkQueue,h,decodeNamedEdges]
  | @read q' tail seen s d tr fresh later ih =>
    let q := (⟨(s,d)::tail,seen⟩ : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    let y := mate s
    let qt := stepQueue (macroOwnerOf v) (macroOwnerSockets v) q (s,y)
    have hqt : qt=appendFresh (macroOwnerOf v) (macroOwnerSockets v) ⟨tail,seen⟩ y d :=
      by simp [qt,q,y,stepQueue,fresh]
    have hv :=
      stepQueue_valid (macroOwnerOf v) (macroOwnerSockets v)
        (macroOwnerSockets_nodup v) (fun o x hn => (macroOwnerSockets_mem_iff v o x).mp hn) valid (s,y)
    have hn : namedMarkQueue v tape (visitIndex idx (macroOwnerOf v y) k) qt.todo =
      namedMarkQueue v tape idx tail ++ (nominalChildren v (sideMark tape y) d).map (fun z => (k,z)) :=
      actualNamedFresh_step v tape idx s y d k tail seen pins valid fresh
    change Valid (macroOwnerOf v) _ qt at hv
    rw [hqt] at hv
    have hnext := ih hv (visitIndex idx (macroOwnerOf v y) k) (k+1)
    rw [← hqt] at hnext
    change physicalNamedEdges v tape q idx k ((s,y)::tr)=
      decodeNamedEdges v (namedMarkQueue v tape idx q.todo) k (physicalEventList v tape q ((s,y)::tr))
    simp only [physicalNamedEdges,physicalEventList,q,List.cons_ne_nil,ite_false,namedMarkQueue,
      List.map_cons,actualNominalEvent,ne_eq,not_true_eq_false,false_or,y,fresh,decodeNamedEdges]
    exact congrArg (List.cons ((idx (macroOwnerOf v s),sideMark tape s),(k,sideMark tape y)))
      (hnext.trans (by rw [hn]; rfl))

#print axioms physicalNamedEdges_decode
end Response.SATModel.EnergyBridge
