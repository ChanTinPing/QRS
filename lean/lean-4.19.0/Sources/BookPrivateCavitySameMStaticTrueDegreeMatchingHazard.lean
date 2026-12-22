module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingClock
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CriticalQuery JSP960.CriticalQuery.Predictable
open scoped BigOperators Classical
noncomputable section

variable {I X V : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  [DecidableEq X] [DecidableEq V]

def gridPastRung (schedule : List (I×X)) (tape : I→X) : List I :=
  (schedule.filter (fun q=>decide (tape q.1=q.2))).map Prod.fst

def gridOneRowFibre (schedule : List (I×X)) (base : I→X) (i : I) (a : X) : Prop :=
  ∀ k,(i,k)∈schedule→(a=k ↔ base i=k)

def gridClockFibre (schedule : List (I×X)) (base tape : I→X) : Prop :=
  ∀ q∈schedule,tape q.1=q.2↔base q.1=q.2

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem grid_clock_fibre_rows (schedule : List (I×X)) (base tape : I→X) :
    gridClockFibre schedule base tape ↔ ∀ i,gridOneRowFibre schedule base i (tape i) := by
  constructor
  · intro h i k hk
    exact h (i,k) hk
  · intro h q hq
    exact h q.1 q.2 hq

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem grid_active_row_all_previous_fail (e : I→V×V) (schedule : List (I×X)) (base : I→X)
    (S : Finset V) (i : I)
    (h1 : (e i).1∈linkMatch S ((gridPastRung schedule base).map e))
    (h2 : (e i).2∈linkMatch S ((gridPastRung schedule base).map e)) :
    ∀ k,(i,k)∈schedule→base i≠k := by
  intro k hk h
  have hR : i∈gridPastRung schedule base := by
    apply List.mem_map.mpr
    refine ⟨(i,k),?_,rfl⟩
    simp [hk,h]
  exact surviving_link_pair_not_rung S ((gridPastRung schedule base).map e) (e i) h1 h2
    (List.mem_map_of_mem hR)

theorem grid_active_matching_conditional_hazard
    (P : I→FiniteLaw X) (e : I→V×V) (schedule : List (I×X)) (base : I→X)
    (S : Finset V) (i : I) (k : X) (hk : (i,k)∉schedule)
    (h1 : (e i).1∈linkMatch S ((gridPastRung schedule base).map e))
    (h2 : (e i).2∈linkMatch S ((gridPastRung schedule base).map e)) :
    probability (piLaw P) (fun x=>gridClockFibre schedule base x ∧ x i=k)*
      probability (P i) (fun a=>∀ l,(i,l)∈schedule→a≠l)=
      probability (piLaw P) (gridClockFibre schedule base)*(P i).mass k := by
  have hF := grid_active_row_all_previous_fail e schedule base S i h1 h2
  have hH : (gridClockFibre schedule base) =
      (fun x=>∀ j,gridOneRowFibre schedule base j (x j)) :=
    funext (fun _=>propext (grid_clock_fibre_rows _ _ _))
  have hS : gridOneRowFibre schedule base i=(fun a=>∀ l,(i,l)∈schedule→a≠l) := by
    funext a
    apply propext
    constructor
    · intro ha l hl he
      exact hF l hl ((ha l hl).mp he)
    · intro ha l hl
      exact iff_of_false (ha l hl) (hF l hl)
  have hAtom : (fun a=>gridOneRowFibre schedule base i a ∧ a=k)=(fun a=>a=k) := by
    funext a
    apply propext
    constructor
    · exact And.right
    · rintro rfl
      refine ⟨?_,rfl⟩
      rw [hS]
      intro l hl he
      exact hk (he ▸ hl)
  have hSingle : probability (P i) (fun a=>a=k)=(P i).mass k := by
    classical
    unfold probability
    rw [Finset.sum_eq_single k]
    · exact ite_eq_left rfl
    · intro x _ hx
      exact ite_eq_right hx
    · exact fun h=>False.elim (h (mem_univ k))
  have hh := finite_clock_history_refines_one_coordinate P (gridOneRowFibre schedule base) i (fun a=>a=k)
  rw [hAtom,hSingle] at hh
  rw [hH,←hS]
  exact hh

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
