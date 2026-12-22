module

public import CriticalQueryTrueResidualForestNativeEarBlocks
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*}

def forestChunkCycle (R : V→V→Prop) (l : List V) : Prop :=
  List.IsChain R l ∧ ∀ x∈l.getLast?,∀ y∈l.head?,R x y

def forestChunkFollows (R : V→V→Prop) (W : E→List V) (a b : E) : Prop :=
  ∀ x∈(W a).getLast?,∀ y∈(W b).head?,R x y

theorem forest_flatMap_chunk_chain (R : V→V→Prop) (W : E→List V) (l : List E)
    (h : List.IsChain R (l.flatMap W)) :
    (∀ e∈l,List.IsChain R (W e)) ∧ List.IsChain (forestChunkFollows R W) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.isChain_append] at h
    obtain ⟨hBlocks,hChain⟩ := ih h.2.1
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact h.1
      · exact hBlocks e he
    · cases l with
      | nil => simp
      | cons b l =>
        refine List.isChain_cons_cons.mpr ⟨?_,hChain⟩
        intro x hx y hy
        apply h.2.2 x hx y
        rw [List.flatMap_cons,List.head?_append]
        cases H : (W b).head? with
        | none => simp [H] at hy
        | some z => simpa [H] using hy

theorem forest_flatMap_chunk_head (W : E→List V) (l : List E)
    (hW : ∀ e∈l,W e≠[]) :
    (l.flatMap W).head?=l.head?.bind (fun e=>(W e).head?) := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [List.flatMap_cons,List.head?_append]
    have h := hW a List.mem_cons_self
    cases H : (W a).head? with
    | none => exact False.elim (h (List.head?_eq_none_iff.mp H))
    | some z => simp [H]

theorem forest_flatMap_chunk_last (W : E→List V) (l : List E)
    (hW : ∀ e∈l,W e≠[]) :
    (l.flatMap W).getLast?=l.getLast?.bind (fun e=>(W e).getLast?) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.getLast?_append,ih (fun e he=>hW e (List.mem_cons_of_mem _ he))]
    cases l with
    | nil => simp
    | cons b l =>
      rw [show a::b::l=[a]++(b::l) from rfl,List.getLast?_append_of_ne_nil [a] (by simp : b::l≠[])]
      have h : (b::l).getLast? ≠ none := by simp
      cases H : (b::l).getLast? with
      | none => exact False.elim (h H)
      | some z =>
        have hZ : z∈b::l := List.mem_of_getLast? H
        have hw := hW z (List.mem_cons_of_mem a hZ)
        cases H' : (W z).getLast? with
        | none => exact False.elim (hw (List.getLast?_eq_none_iff.mp H'))
        | some y => simp [H']

theorem forest_flatMap_chunk_cycle (R : V→V→Prop) (W : E→List V) (l : List E)
    (hW : ∀ e∈l,W e≠[]) (h : forestChunkCycle R (l.flatMap W)) :
    (∀ e∈l,List.IsChain R (W e)) ∧ forestChunkCycle (forestChunkFollows R W) l := by
  obtain ⟨hI,hC⟩ := forest_flatMap_chunk_chain R W l h.1
  refine ⟨hI,hC,?_⟩
  intro x hx y hy a ha b hb
  apply h.2 a ?_ b ?_
  · rw [forest_flatMap_chunk_last W l hW]
    have e : l.getLast?=some x := by simpa using hx
    simpa [e] using ha
  · rw [forest_flatMap_chunk_head W l hW]
    have e : l.head?=some y := by simpa using hy
    simpa [e] using hb

theorem forest_ear_chunk_inner (R : V→V→Prop) (e : ForestEarBlock V)
    (h : List.IsChain R e.word) :
    List.IsChain R (e.outside++[e.reentry]) ∧ List.IsChain R (e.reentry::e.polygonTail) := by
  constructor
  · exact h.prefix ⟨e.polygonTail,by simp [ForestEarBlock.word,List.append_assoc]⟩
  · exact h.suffix ⟨e.outside,rfl⟩

#print axioms forest_flatMap_chunk_cycle
#print axioms forest_ear_chunk_inner
end
end JSP960.CriticalQuery.FixedSample
