module

public import CriticalQueryTrueResidualForestHeatBathActualTV
public import CriticalQueryTrueResidualForestActualWeights
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V X : Type*} [Fintype V] [DecidableEq E]

def forestEditChanged (S T : Finset E) (e : E) : Prop :=
  (e∈S ∧ e∉T) ∨ (e∈T ∧ e∉S)

def forestEditRegion (a b : E→V) (S T : Finset E) : Finset V :=
  univ.filter (fun v=>∃ e,forestEditChanged S T e ∧
    ((forestGraphicGraph a b S).Reachable v (a e) ∨ (forestGraphicGraph a b S).Reachable v (b e) ∨
     (forestGraphicGraph a b T).Reachable v (a e) ∨ (forestGraphicGraph a b T).Reachable v (b e)))

def forestEditExterior (a b : E→V) (S T : Finset E) (f : V→X) : V→Option X :=
  fun v=>if v∈forestEditRegion a b S T then none else some (f v)

theorem forest_edit_region_symmetric (a b : E→V) (S T : Finset E) :
    forestEditRegion a b S T=forestEditRegion a b T S := by
  ext v
  simp only [forestEditRegion,mem_filter,mem_univ,true_and]
  unfold forestEditChanged
  constructor <;> rintro ⟨e,he,hv⟩ <;> exact ⟨e,by tauto,by tauto⟩

theorem forest_edit_exterior_symmetric (a b : E→V) (S T : Finset E) (f : V→X) :
    forestEditExterior a b S T f=forestEditExterior a b T S f := by
  unfold forestEditExterior
  rw [forest_edit_region_symmetric]

omit [Fintype V] in
theorem forest_edit_changed_insert (S : Finset E) (e : E) (he : e∉S) (u : E) :
    forestEditChanged S (insert e S) u ↔ u=e := by
  constructor
  · intro hu
    rcases hu with h|h
    · exact False.elim (h.2 (mem_insert_of_mem h.1))
    · exact (mem_insert.mp h.1).resolve_right h.2
  · rintro rfl
    exact Or.inr ⟨mem_insert_self _ _,he⟩

omit [Fintype V] in
theorem forest_graphic_insert_decidable (a b : E→V) (S : Finset E) (e : E) :
    forestGraphicGraph a b (insert e S)=forestWithEdge (forestGraphicGraph a b S) (a e) (b e) := by
  convert forest_graphic_insert a b S e using 2
  ext i
  simp only [mem_insert]

theorem forest_edit_region_insert (a b : E→V) (S : Finset E) (e : E) (he : e∉S)
    (hNe : a e≠b e) (v : V) :
    v∈forestEditRegion a b S (insert e S) ↔
      (forestGraphicGraph a b S).Reachable v (a e) ∨ (forestGraphicGraph a b S).Reachable v (b e) := by
  simp only [forestEditRegion,mem_filter,mem_univ,true_and,forest_edit_changed_insert S e he]
  constructor
  · rintro ⟨i,rfl,hr⟩
    rw [forest_graphic_insert_decidable,forest_withEdge_reachable_iff _ _ _ _ _ hNe,
      forest_withEdge_reachable_iff _ _ _ _ _ hNe] at hr
    tauto
  · intro hr
    exact ⟨e,rfl,by tauto⟩

theorem forest_edit_region_no_cross (a b : E→V) (S T : Finset E) (u v : V)
    (hu : u∈forestEditRegion a b S T) (hv : v∉forestEditRegion a b S T)
    (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S)
    (hNe : ∀ i,a i≠b i) :
    ¬(forestGraphicGraph a b S).Adj u v ∧ ¬(forestGraphicGraph a b T).Adj u v := by
  have h (A : Finset E) (e : E) (he : e∉A) (hU : u∈forestEditRegion a b A (insert e A))
      (hV : v∉forestEditRegion a b A (insert e A)) :
      ¬(forestGraphicGraph a b A).Adj u v ∧ ¬(forestGraphicGraph a b (insert e A)).Adj u v := by
    rw [forest_edit_region_insert a b A e he (hNe e)] at hU hV
    have hA : ¬(forestGraphicGraph a b A).Adj u v := fun hAdj=>
      hV (hU.imp (hAdj.symm.reachable.trans) (hAdj.symm.reachable.trans))
    refine ⟨hA,?_⟩
    rw [forest_graphic_insert_decidable,forest_withEdge_adj]
    rintro (ho|⟨hh,_⟩)
    · exact hA ho
    · rcases hh with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact hV (Or.inr SimpleGraph.Reachable.rfl)
      · exact hV (Or.inl SimpleGraph.Reachable.rfl)
  rcases hNear with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · exact h S e he hu hv
  · rw [forest_edit_region_symmetric] at hu hv
    exact (h T e he hu hv).symm

end
end JSP960.CriticalQuery.Predictable

