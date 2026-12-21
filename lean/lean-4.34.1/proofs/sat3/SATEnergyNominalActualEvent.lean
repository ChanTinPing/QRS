module

public import SATEnergyNominalReplay
public import SATEnergyActualLiveFilled
@[expose] public section

/-! The next semantic event on a literal pairing fibre. Silent padding is not a fresh query.
A real hole always raises the same failed event as a repeated old owner. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {X A : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)
variable {rev : A → A} {col : MacroSocket n u → A}

def physicalNominalReport (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (tr : List (MacroSocket n u × MacroSocket n u)) : List (NominalEvent X u) :=
  (tr.foldl (physicalMarkReportStep v tape) (q,[])).2

theorem physicalMarkReport_queue (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (z : List (NominalEvent X u)) (tr : List (MacroSocket n u×MacroSocket n u)) :
    (tr.foldl (physicalMarkReportStep v tape) (q,z)).1 =
      physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr := by
  induction tr generalizing q z with
  | nil => rfl
  | cons e tr ih =>
    simp only [List.foldl_cons,physicalMarkReportStep,physicalQueue]
    exact ih _ _

theorem physicalNominalReport_append
    (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (tr : List (MacroSocket n u × MacroSocket n u)) (e : MacroSocket n u × MacroSocket n u) :
    physicalNominalReport v tape q (tr++[e]) = physicalNominalReport v tape q tr ++
      [actualNominalEvent v tape (physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr) e] := by
  simp only [physicalNominalReport,List.foldl_append,List.foldl_cons,List.foldl_nil,physicalMarkReportStep]
  rw [physicalMarkReport_queue]

theorem actualNominalEvent_live
    (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (hq : Valid (macroOwnerOf v) ∅ q) (dummy : MacroSocket n u)
    (P Q : Pairing rev col) (j : ℕ)
    (hist : mateTrace Q (scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy) j =
      mateTrace P (scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy) j) :
    let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
    let tr := mateTrace P next j
    let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr
    let x := next tr
    actualNominalEvent v tape z (x,Q.mate x) =
      if z.todo=[] then .idle
      else if Q.Hole x then .abort
      else if macroOwnerOf v (Q.mate x)∈z.owners then .abort
      else .got (sideMark tape (Q.mate x)) := by
  let next := scheduledSource (macroOwnerOf v) (macroOwnerSockets v) q dummy
  let tr := mateTrace P next j
  let z := physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr
  let x := next tr
  change actualNominalEvent v tape z (x,Q.mate x) =
    (if z.todo=[] then .idle else if Q.Hole x then .abort else if macroOwnerOf v (Q.mate x)∈z.owners then .abort
      else .got (sideMark tape (Q.mate x)))
  have valid := actualQueue_valid (macroOwnerOf v) (macroOwnerSockets v)
    (macroOwnerSockets_nodup v) (fun o s hs => (macroOwnerSockets_mem_iff v o s).mp hs)
    q hq dummy Q j
  dsimp only at valid
  rw [hist] at valid
  change Valid (macroOwnerOf v) _ z at valid
  cases eq : z.todo with
  | nil => simp [actualNominalEvent,eq]
  | cons a t =>
    obtain ⟨s,d⟩ := a
    have heq : (physicalQueue (macroOwnerOf v) (macroOwnerSockets v) q tr).todo=(s,d)::t := eq
    have hx : x=s := by simp only [x,next,scheduledSource,heq]
    have hm := (fresh_head (macroOwnerOf v) valid eq).2
    rw [← hx] at hm
    simp only [actualNominalEvent,eq,List.cons_ne_nil,ite_false]
    have he : (x≠s ∨ macroOwnerOf v (Q.mate x)∈z.owners) =
        (macroOwnerOf v (Q.mate x)∈z.owners) := propext (or_iff_right_of_imp (fun h => (h hx).elim))
    simp only [he]
    by_cases hh : Q.Hole x
    · have hy : macroOwnerOf v (Q.mate x)∈z.owners := by rwa [Q.mate_hole hh]
      rw [ite_eq_left hy,ite_eq_left hh]
    · rw [ite_eq_right hh]

#print axioms physicalMarkReport_queue
#print axioms physicalNominalReport_append
#print axioms actualNominalEvent_live
end Response.SATModel.EnergyBridge
