module

public import TrueFourCycleHigherOffClockSwap
public import TrueFourCycleHigherOffPhysicalPalette
public import TrueFourCycleHigherOffFiniteCells
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical
noncomputable section

def higherOffIsolated {K : Type*} [DecidableEq K] (active : Finset (Fin 4))
    (support : Fin 4 → Finset K) : Finset (Fin 4) :=
  active.filter (fun i => ∀ j∈active,j≠i → Disjoint (support i) (support j))

def higherOffLeastIsolated {K : Type*} [DecidableEq K] (active : Finset (Fin 4))
    (support : Fin 4 → Finset K) : Option (Fin 4) :=
  if h : (higherOffIsolated active support).Nonempty then
    some ((higherOffIsolated active support).min' h)
  else none

theorem higher_off_least_isolated_spec {K : Type*} [DecidableEq K] (active : Finset (Fin 4))
    (support : Fin 4→Finset K) {i : Fin 4}
    (h : higherOffLeastIsolated active support=some i) :
    i∈active ∧ ∀ j∈active,j≠i → Disjoint (support i) (support j) := by
  unfold higherOffLeastIsolated at h
  split at h
  · rename_i hN
    have hi := Option.some.inj h
    have hm := (higherOffIsolated active support).min'_mem hN
    rw [hi] at hm
    exact Finset.mem_filter.mp hm
  · cases h

def higherOffPlan {K : Type*} [DecidableEq K] (active : Finset (Fin 4))
    (shared replica : Fin 4→Finset K) : Equiv.Perm (Option (Fin 4)×K) :=
  match higherOffLeastIsolated active (fun j=>shared j∪replica j) with
  | none => Equiv.refl _
  | some i => higherOffReadKeySwap none (some i) (shared i∪replica i)

theorem higher_off_plan_stable_if_pooled_equal {K : Type*} [DecidableEq K]
    (active : Finset (Fin 4)) (x y x' y' : Fin 4→Finset K)
    (h : ∀ j,x' j∪y' j=x j∪y j) :
    higherOffPlan active x' y'=higherOffPlan active x y := by
  unfold higherOffPlan
  have hh : (fun j => x' j∪y' j)=(fun j => x j∪y j) := funext h
  rw [hh]
  cases higherOffLeastIsolated active (fun j=>x j∪y j) <;> simp_all

theorem higher_off_plan_stable_under_selected_trace_exchange {K : Type*} [DecidableEq K]
    (active : Finset (Fin 4)) (x y x' y' : Fin 4→Finset K) (i : Fin 4)
    (hi : x' i=y i ∧ y' i=x i) (hj : ∀ j,j≠i → x' j=x j ∧ y' j=y j) :
    higherOffPlan active x' y'=higherOffPlan active x y := by
  apply higher_off_plan_stable_if_pooled_equal
  intro j
  by_cases he : j=i
  · subst j
    rw [hi.1,hi.2,Finset.union_comm]
  · rw [(hj j he).1,(hj j he).2]

#print axioms higher_off_plan_stable_under_selected_trace_exchange
end
end JSP960.TrueFourCycle
