module

public import CriticalQueryTrueResidualForestHeatBathActualComponent
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def forestActualComponent (a b : E→V) (S : Finset E) (C : Finset V) : Prop :=
  ∃ c : (forestGraphicGraph a b S).ConnectedComponent,forestComponentVertices c=C

def forestActualHit (a b : E→V) (p : ℝ) (S T : Finset E) (C : Finset V) : ℝ :=
  if 0<edgeHeatBathRate p S T ∧ forestActualComponent a b S C ∧ forestEditTouches a b S T C
  then 1 else 0

def forestActualComponentSize (a b : E→V) (S : Finset E) (C : Finset V) : ℝ :=
  if forestActualComponent a b S C then C.card else 0

omit [Fintype E] [DecidableEq V] in
theorem forest_actual_hit_nonneg (a b : E→V) (p : ℝ) (S T : Finset E) (C : Finset V) :
    0≤forestActualHit a b p S T C := by unfold forestActualHit; split <;> norm_num

omit [Fintype E] in
theorem forest_actual_hit_sum (a b : E→V) (p : ℝ) (S T : Finset E) :
    (∑ C,forestActualHit a b p S T C)≤2 := by
  classical
  by_cases hPos : 0<edgeHeatBathRate p S T
  · let G := forestGraphicGraph a b S
    have he : ∃ e,∀ C,forestEditTouches a b S T C ↔ a e∈C ∨ b e∈C := by
      by_cases hB : edgeBirthNeighbor S T
      · obtain ⟨e,he,rfl⟩:=hB
        exact ⟨e,fun C=>forest_edit_touches_birth a b S C e he⟩
      · by_cases hD : edgeBirthNeighbor T S
        · obtain ⟨e,he,hr⟩:=hD
          have hei : e∈S := by rw [hr]; simp
          have hE : T=S.erase e := by rw [hr,erase_insert he]
          exact ⟨e,fun C=>hE.symm ▸ forest_edit_touches_death a b S C e hei⟩
        · simp [edgeHeatBathRate,hB,hD] at hPos
    obtain ⟨e,hE⟩ := he
    let aC := forestComponentVertices (G.connectedComponentMk (a e))
    let bC := forestComponentVertices (G.connectedComponentMk (b e))
    have hm (C : Finset V) (h : forestActualComponent a b S C ∧ forestEditTouches a b S T C) :
        C∈({aC,bC}:Finset (Finset V)) := by
      obtain ⟨c,rfl⟩:=h.1
      have hC := (hE _).mp h.2
      simp only [forestComponentVertices,mem_filter,mem_univ,true_and,ConnectedComponent.mem_supp_iff] at hC
      simp only [mem_insert,mem_singleton]
      rcases hC with he'|he'
      · left
        exact congrArg forestComponentVertices he'.symm
      · right
        exact congrArg forestComponentVertices he'.symm
    calc
      _ ≤ ∑ C : Finset V,if C∈({aC,bC}:Finset (Finset V)) then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro C _
        unfold forestActualHit
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact (h₂ (hm C h₁.2)).elim
        · norm_num
        · exact le_rfl
      _ ≤ _ := by
        rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (show ({aC,bC}:Finset (Finset V)).card≤2 from (card_insert_le _ _).trans (by simp))
  · simp [forestActualHit,hPos]

theorem forest_actual_hit_load (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ e,a e≠b e) (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (x : FeasibleEdgeState E (forestGraphicFeasible a b)) (C : Finset V) :
    (∑ y : FeasibleEdgeState E (forestGraphicFeasible a b),
      edgeHeatBathRate p x.val y.val*forestActualHit a b p x.val y.val C) ≤
      (p*(Fintype.card V:ℝ)+1-p)*forestActualComponentSize a b x.val C := by
  classical
  by_cases hC : forestActualComponent a b x.val C
  · rw [forestActualComponentSize,ite_eq_left hC]
    have hb (y : FeasibleEdgeState E (forestGraphicFeasible a b)) :
        edgeHeatBathRate p x.val y.val*forestActualHit a b p x.val y.val C≤
          if forestEditTouches a b x.val y.val C then edgeHeatBathRate p x.val y.val else 0 := by
      unfold forestActualHit
      split_ifs with h₁ h₂ h₂
      · rw [mul_one]
      · exact (h₂ h₁.2.2).elim
      · rw [mul_zero]; exact edge_heat_bath_rate_nonneg p hp hp1 _ _
      · rw [mul_zero]
    obtain ⟨c,hc⟩:=hC
    exact (sum_le_sum fun y _=>hb y).trans (hc ▸ forest_graphic_component_edit_rate a b hI hNe p hp hp1 x c)
  · simp [forestActualHit,forestActualComponentSize,hC]

end
end JSP960.CriticalQuery.Predictable

