module

public import CriticalQueryTrueResidualForestHeatBathOccupied
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def forestEditTouches (a b : E→V) (S T : Finset E) (C : Finset V) : Prop :=
  ∃ e,(e∈S ∧ e∉T ∨ e∈T ∧ e∉S) ∧ (a e∈C ∨ b e∈C)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem forest_edit_touches_birth (a b : E→V) (S : Finset E) (C : Finset V)
    (e : E) (he : e∉S) :
    forestEditTouches a b S (insert e S) C ↔ a e∈C ∨ b e∈C := by
  constructor
  · rintro ⟨i,hδ,hC⟩
    have hi : i=e := by
      rcases hδ with h | h
      · exact False.elim (h.2 (mem_insert_of_mem h.1))
      · exact (mem_insert.mp h.1).resolve_right h.2
    simpa [hi] using hC
  · intro hC
    exact ⟨e,Or.inr ⟨mem_insert_self _ _,he⟩,hC⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem forest_edit_touches_death (a b : E→V) (S : Finset E) (C : Finset V)
    (e : E) (he : e∈S) :
    forestEditTouches a b S (S.erase e) C ↔ a e∈C ∨ b e∈C := by
  have hSym : forestEditTouches a b S (S.erase e) C=
      forestEditTouches a b (S.erase e) S C := by
    unfold forestEditTouches
    simp only [or_comm (a:=_ ∧ _) (b:=_ ∧ _)]
  rw [hSym]
  have hOut : e∉S.erase e := not_mem_erase _ _
  simpa only [insert_erase he] using forest_edit_touches_birth a b (S.erase e) C e hOut

theorem forest_graphic_component_edit_rate
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ i,a i≠b i) (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (x : FeasibleEdgeState E (forestGraphicFeasible a b))
    (c : (forestGraphicGraph a b x.val).ConnectedComponent) :
    (∑ y : FeasibleEdgeState E (forestGraphicFeasible a b),
      if forestEditTouches a b x.val y.val (forestComponentVertices c) then edgeHeatBathRate p x.val y.val else 0) ≤
      (p*(Fintype.card V:ℝ)+1-p)*((forestComponentVertices c).card:ℝ) := by
  classical
  let C := forestComponentVertices c
  let A := (univ : Finset E).filter (fun e=>a e∈C ∨ b e∈C)
  let B := x.val.filter (fun e=>a e∈c.supp ∨ b e∈c.supp)
  apply forest_heatbath_local_component_rate (forestGraphicFeasible a b) a b hI p hp hp1 x C
    (fun y=>forestEditTouches a b x.val y.val C) A B
  · intro y e he hY hC
    rw [hY,forest_edit_touches_birth a b x.val C e he] at hC
    exact mem_filter.mpr ⟨mem_univ _,hC⟩
  · intro y e he hY hC
    rw [hY,forest_edit_touches_death a b x.val C e he] at hC
    refine mem_filter.mpr ⟨he,?_⟩
    change a e∈c.supp ∨ b e∈c.supp
    simpa [C,forestComponentVertices] using hC
  · exact fun e h=>(mem_filter.mp h).2
  · exact forest_graphic_occupied_component_count a b hI hNe x.val x.property c

end
end JSP960.CriticalQuery.Predictable

