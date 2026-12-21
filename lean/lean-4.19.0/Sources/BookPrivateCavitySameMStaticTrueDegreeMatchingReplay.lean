module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingHazard
public import BookPrivateCavitySameMStaticTrueDegreeMatchingVariance
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CriticalQuery JSP960.CriticalQuery.Predictable
open scoped BigOperators Classical
noncomputable section

variable {I X V : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  [DecidableEq X] [DecidableEq V]

def gridMatchState (e : I→V×V) (S : Finset V) (schedule : List (I×X)) (x : I→X) : Finset V :=
  linkMatch S ((gridPastRung schedule x).map e)

def gridClockHazard (P : I→FiniteLaw X) (p : List (I×X)) (q : I×X) : ℝ :=
  (P q.1).mass q.2/probability (P q.1) (fun a=>∀ l,(q.1,l)∈p→a≠l)

def gridClockSchedule (P : I→FiniteLaw X) (e : I→V×V) :
    List (I×X)→ List (I×X)→List ((V×V)×ℝ)
  | _,[]=>[]
  | p,q::r=>(e q.1,gridClockHazard P p q)::gridClockSchedule P e (p++[q]) r

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem gridClockFibre_append_singleton (p : List (I×X)) (q : I×X) (a x : I→X) :
    gridClockFibre (p++[q]) a x ↔ gridClockFibre p a x ∧ (x q.1=q.2↔a q.1=q.2) := by
  constructor
  · intro h
    exact ⟨fun b hb=>h b (List.mem_append_left _ hb),h q (List.mem_append_right _ (by simp))⟩
  · rintro ⟨h,hh⟩ b hb
    rcases List.mem_append.mp hb with hb|hb
    · exact h b hb
    · have he : b=q := by simpa only [List.mem_singleton] using hb
      subst b
      exact hh

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem gridMatchState_append_singleton (e : I→V×V) (S : Finset V)
    (p : List (I×X)) (q : I×X) (x : I→X) :
    gridMatchState e S (p++[q]) x =
      if x q.1=q.2 then linkMatchStep (gridMatchState e S p x) (e q.1)
      else gridMatchState e S p x := by
  unfold gridMatchState gridPastRung
  rw [List.filter_append,List.map_append,List.map_append,linkMatch_append]
  by_cases h : x q.1=q.2
  · simp [h,linkMatch]
  · simp [h,linkMatch]

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem gridMatchState_eq_on_fibre (e : I→V×V) (S : Finset V)
    (p : List (I×X)) (a x : I→X) (h : gridClockFibre p a x) :
    gridMatchState e S p x=gridMatchState e S p a := by
  unfold gridMatchState gridPastRung
  have hFilt : List.filter (fun q : I×X=>decide (x q.1=q.2)) p =
      List.filter (fun q=>decide (a q.1=q.2)) p :=
    List.filter_congr (fun q hq=>Bool.decide_congr (h q hq))
  rw [hFilt]

theorem grid_active_matching_hazard_mass
    (P : I→FiniteLaw X) (e : I→V×V) (S : Finset V)
    (p : List (I×X)) (q : I×X) (base : I→X) (hk : q∉p)
    (h1 : (e q.1).1∈gridMatchState e S p base)
    (h2 : (e q.1).2∈gridMatchState e S p base) :
    probability (piLaw P) (fun x=>gridClockFibre p base x ∧ x q.1=q.2)=
      probability (piLaw P) (gridClockFibre p base)*gridClockHazard P p q := by
  let m := probability (P q.1) (fun a=>∀ l,(q.1,l)∈p→a≠l)
  have hm : 0≤m := sum_nonneg (fun _ _=>by split <;> first | exact (P q.1).nonneg _ | exact le_rfl)
  have hh := grid_active_matching_conditional_hazard P e p base S q.1 q.2 (by simpa using hk) h1 h2
  change probability (piLaw P) (fun x=>gridClockFibre p base x ∧ x q.1=q.2)*m=
    probability (piLaw P) (gridClockFibre p base)*(P q.1).mass q.2 at hh
  by_cases hn : m=0
  · have hB : probability (piLaw P) (gridClockFibre p base)=0 := by
      have hH : (gridClockFibre p base) =
          (fun x=>∀ j,gridOneRowFibre p base j (x j)) :=
        funext (fun _=>propext (grid_clock_fibre_rows _ _ _))
      rw [hH,finite_clock_rectangle_mass]
      refine prod_eq_zero (mem_univ q.1) ?_
      have hF := grid_active_row_all_previous_fail e p base S q.1 h1 h2
      have hS : gridOneRowFibre p base q.1=(fun a=>∀ l,(q.1,l)∈p→a≠l) := by
        funext a
        apply propext
        constructor
        · intro ha l hl he
          exact hF l hl ((ha l hl).mp he)
        · intro ha l hl
          exact iff_of_false (ha l hl) (hF l hl)
      rw [hS]
      exact hn
    rw [hB,zero_mul]
    apply le_antisymm
    · rw [←hB]
      exact probability_mono _ _ _ (fun _ h=>h.1)
    · exact sum_nonneg (fun _ _=>by split <;> first | exact (piLaw P).nonneg _ | exact le_rfl)
  · apply (eq_div_iff hn).mpr at hh
    rw [hh]
    change _ = probability (piLaw P) (gridClockFibre p base)*((P q.1).mass q.2/m)
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
