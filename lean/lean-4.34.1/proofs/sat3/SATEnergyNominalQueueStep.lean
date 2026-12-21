module

public import SATEnergyNominalWordGeometry
@[expose] public section

/-!
# Project one physical queue step to the real marked-state transition

The ideal queue uses no physical copy indices. It keeps only a side,
whole macro word, port position and remaining depth for each entry.
Its next color is determined by the head. The only non-geometric input
of a step is an actually observed target mark, or an abort.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

variable {X : Type} {n u p : ℕ} (v : Inventory p u)

def markQueue (tape : Fin n → X) (todo : List (MacroSocket n u×ℕ)) :
    List (SideMark X u×ℕ) := todo.map (fun e => (sideMark tape e.1,e.2))

def nominalChildren (m : SideMark X u) (d : ℕ) : List (SideMark X u×ℕ) :=
  if d=0 then []
  else ((localMarks v m).filter (fun z => decide (z≠m))).map (fun z => (z,d-1))

theorem physicalChildren_mark (tape : Fin n → X) (y : MacroSocket n u) (d : ℕ) :
    markQueue tape (SocketQueue.children (macroOwnerOf v) (macroOwnerSockets v) y d) =
      nominalChildren v (sideMark tape y) d := by
  classical
  by_cases hd : d=0
  · simp [SocketQueue.children,nominalChildren,markQueue,hd]
  · rw [SocketQueue.children,nominalChildren,ite_eq_right hd,ite_eq_right hd]
    unfold markQueue
    rw [List.map_map,← actualOwnerList_mark v tape y,List.filter_map,List.map_map]
    have hh : ((macroOwnerSockets v (macroOwnerOf v y)).filter (fun z =>
      @decide (z≠y) (@instDecidableNot (z=y) (Classical.propDecidable (z=y))))) =
        (macroOwnerSockets v (macroOwnerOf v y)).filter (fun z => decide (sideMark tape z≠sideMark tape y)) := by
      apply List.filter_congr
      intro z hz
      by_cases h : z=y
      · subst z
        simp
      · have hmark := fun he => h ((actualOwnerMark_eq_iff v tape z y
            ((macroOwnerSockets_mem_iff v _ z).mp hz)).mp he)
        have hmark' : sideMark tape z ≠ sideMark tape y := hmark
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun _ => hmark',fun _ => h⟩
    exact congrArg (List.map (fun z => (sideMark tape z,d-1))) hh

def nominalQueueStep (todo : List (SideMark X u×ℕ)) (read : Option (SideMark X u)) : List (SideMark X u×ℕ) :=
  match todo with
  | [] => []
  | (_,d)::tail =>
    match read with
    | none => []
    | some m => tail++nominalChildren v m d

theorem actualStep_mark_queue (tape : Fin n → X) (q : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (e : MacroSocket n u×MacroSocket n u)
    (h : ∀ x d t,q.todo=(x,d)::t → e.1=x) :
    markQueue tape (SocketQueue.stepQueue (macroOwnerOf v) (macroOwnerSockets v) q e).todo =
      nominalQueueStep v (markQueue tape q.todo)
        (if macroOwnerOf v e.2∈q.owners then none else some (sideMark tape e.2)) := by
  rcases q with ⟨todo,seen⟩
  cases todo with
  | nil => rfl
  | cons a tail =>
    rcases a with ⟨x,d⟩
    have hₓ : e.1=x := h x d tail rfl
    by_cases hₒ : macroOwnerOf v e.2∈seen
    · simp [SocketQueue.stepQueue,SocketQueue.stopped,markQueue,nominalQueueStep,hₒ]
    · simp only [SocketQueue.stepQueue,hₓ,ne_eq,not_true_eq_false,false_or,hₒ,ite_false,
        markQueue,List.map_cons,nominalQueueStep,SocketQueue.appendFresh,List.map_append]
      exact congrArg (fun t => markQueue tape tail++t) (physicalChildren_mark v tape e.2 d)

#print axioms physicalChildren_mark
#print axioms actualStep_mark_queue
end Response.SATModel.EnergyBridge
