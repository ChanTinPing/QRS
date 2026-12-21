module

public import SATEnergyNominalQueueStep
@[expose] public section

/-! Give distinct visit numbers to fresh actual owners. Reading a whole macro word
does not identify unrelated variables that happen to have the same word and slot. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge
open SocketQueue

variable {X : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)

def namedMarkQueue (idx : MacroOwner n u p → ℕ) (q : List (MacroSocket n u×ℕ)) :
    List (ℕ×(SideMark X u×ℕ)) :=
  q.map (fun x => (idx (macroOwnerOf v x.1),sideMark tape x.1,x.2))

def visitIndex (idx : MacroOwner n u p → ℕ) (a : MacroOwner n u p) (k : ℕ) :
    MacroOwner n u p → ℕ :=
  fun b => if b=a then k else idx b

theorem namedMarkQueue_old_tail (q : List (MacroSocket n u×ℕ))
    (idx : MacroOwner n u p → ℕ) (a : MacroOwner n u p) (k : ℕ)
    (fresh : ∀ e∈q,macroOwnerOf v e.1≠a) :
    namedMarkQueue v tape (visitIndex idx a k) q=namedMarkQueue v tape idx q := by
  unfold namedMarkQueue
  apply List.map_congr_left
  intro e he
  simp [visitIndex,fresh e he]

theorem namedMarkQueue_fresh_children (idx : MacroOwner n u p → ℕ)
    (y : MacroSocket n u) (d k : ℕ) :
    namedMarkQueue v tape (visitIndex idx (macroOwnerOf v y) k)
      (children (macroOwnerOf v) (macroOwnerSockets v) y d) =
    (nominalChildren v (sideMark tape y) d).map (fun z => (k,z)) := by
  have h₁ := physicalChildren_mark v tape y d
  rw [← h₁]
  unfold namedMarkQueue markQueue
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨s,e⟩ he
  have hs : s∈macroOwnerSockets v (macroOwnerOf v y) := by
    rw [children] at he
    split_ifs at he
    · cases he
    · obtain ⟨z,hz,he⟩ := List.mem_map.mp he
      have he' := congrArg Prod.fst he
      change z=s at he'
      subst z
      exact (List.mem_filter.mp hz).1
  have ho := (macroOwnerSockets_mem_iff v _ s).mp hs
  simp [visitIndex,ho]

theorem actualNamedFresh_step
    (idx : MacroOwner n u p → ℕ) (s y : MacroSocket n u) (d k : ℕ)
    (tail : List (MacroSocket n u×ℕ)) (seen : Finset (MacroOwner n u p)) (pins : Finset (MacroSocket n u))
    (valid : Valid (macroOwnerOf v) pins ⟨(s,d)::tail,seen⟩)
    (fresh : macroOwnerOf v y∉seen) :
    namedMarkQueue v tape (visitIndex idx (macroOwnerOf v y) k)
      (stepQueue (macroOwnerOf v) (macroOwnerSockets v) ⟨(s,d)::tail,seen⟩ (s,y)).todo =
      namedMarkQueue v tape idx tail ++
        (nominalChildren v (sideMark tape y) d).map (fun z => (k,z)) := by
  have hh : ∀ e∈tail,macroOwnerOf v e.1≠macroOwnerOf v y := by
    intro e he hn
    have hmem : e.1∈((s,d)::tail).map Prod.fst := List.mem_map.mpr ⟨e,List.mem_cons_of_mem _ he,rfl⟩
    exact fresh (hn ▸ (valid.2.1 e.1 hmem).1)
  have hs : stepQueue (macroOwnerOf v) (macroOwnerSockets v) ⟨(s,d)::tail,seen⟩ (s,y) =
      appendFresh (macroOwnerOf v) (macroOwnerSockets v) ⟨tail,seen⟩ y d := by
    simp [stepQueue,fresh]
  rw [hs]
  change namedMarkQueue v tape (visitIndex idx (macroOwnerOf v y) k)
    (tail++children (macroOwnerOf v) (macroOwnerSockets v) y d)=_
  have ha : namedMarkQueue v tape (visitIndex idx (macroOwnerOf v y) k)
      (tail++children (macroOwnerOf v) (macroOwnerSockets v) y d) =
      namedMarkQueue v tape (visitIndex idx (macroOwnerOf v y) k) tail ++
      namedMarkQueue v tape (visitIndex idx (macroOwnerOf v y) k)
        (children (macroOwnerOf v) (macroOwnerSockets v) y d) := by
    simp only [namedMarkQueue,List.map_append]
  rw [ha,namedMarkQueue_old_tail v tape tail idx _ k hh,namedMarkQueue_fresh_children]

#print axioms actualNamedFresh_step
end Response.SATModel.EnergyBridge
