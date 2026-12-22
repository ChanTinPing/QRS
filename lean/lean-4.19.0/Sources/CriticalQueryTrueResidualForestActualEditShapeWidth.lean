module

public import CriticalQueryTrueResidualForestActualLocalTopWidth
public import CriticalQueryTrueResidualForestActualEditFootprintExact
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq E]

omit [Fintype V] in
theorem forest_reachable_induced_closed {G : SimpleGraph V} {R : Set V}
    (hR : ∀ u∈R,∀ v,G.Adj u v→v∈R) {u v : R} (h : G.Reachable u.val v.val) :
    (G.induce R).Reachable u v := by
  obtain ⟨w⟩:=h
  have he {a b : V} (w : G.Walk a b) (ha : a∈R) (hb : b∈R) :
      (G.induce R).Walk ⟨a,ha⟩ ⟨b,hb⟩ := by
    induction w with
    | nil => exact .nil
    | @cons u v w adj rest ih =>
      have hv := hR u ha v adj
      have hAdj : (G.induce R).Adj ⟨u,ha⟩ ⟨v,hv⟩ := adj
      exact .cons hAdj (ih hv hb)
  exact ⟨he w u.property v.property⟩

theorem forest_edit_region_old_has_two_roots (a b : E→V) (S T : Finset E)
    (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S) (hNe : ∀ i,a i≠b i) :
    ∃ (u v : ForestEditInside a b S T),
      ∀ w : ForestEditInside a b S T,
        ((forestGraphicGraph a b S).induce (↑(forestEditRegion a b S T) : Set V)).Reachable w u ∨
        ((forestGraphicGraph a b S).induce (↑(forestEditRegion a b S T) : Set V)).Reachable w v := by
  have hBack : ∃ e,∀ x,x∈forestEditRegion a b S T ↔ (forestGraphicGraph a b S).Reachable x (a e) ∨
      (forestGraphicGraph a b S).Reachable x (b e) := by
    rcases hNear with ⟨e,he,rfl⟩|⟨e,he,hr⟩
    · exact ⟨e,forest_edit_region_insert a b S e he (hNe e)⟩
    · have hi : e∈S := by rw [hr]; simp
      have hT : T=S.erase e := by rw [hr,erase_insert he]
      rw [hT]
      exact ⟨e,forest_edit_region_death a b S e hi (hNe e)⟩
  obtain ⟨e,hE⟩:=hBack
  let u : ForestEditInside a b S T := ⟨a e,(hE _).mpr (Or.inl SimpleGraph.Reachable.rfl)⟩
  let v : ForestEditInside a b S T := ⟨b e,(hE _).mpr (Or.inr SimpleGraph.Reachable.rfl)⟩
  have hC (u : V) (hu : u∈forestEditRegion a b S T) (v : V) (hAdj : (forestGraphicGraph a b S).Adj u v) :
      v∈forestEditRegion a b S T := by
    by_contra hv
    exact (forest_edit_region_no_cross a b S T u v hu hv hNear hNe).1 hAdj
  exact ⟨u,v,fun w=>((hE _).mp w.property).imp
    (forest_reachable_induced_closed hC) (forest_reachable_induced_closed hC)⟩

theorem forest_edit_actual_shape_max_width (a b : E→V) (S T : Finset E)
    (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S) (hNe : ∀ i,a i≠b i)
    (t : ForestShape) (e : ForestPosition t ≃ ForestEditInside a b S T)
    (hA : ∀ i j,forestPosAdj t i j↔(forestGraphicGraph a b S).Adj (e i).val (e j).val)
    (d : ℕ) (hD : ∀ x,(forestGraphicGraph a b S).degree x≤d) : t.maxWidth≤max 2 d := by
  classical
  let G := forestGraphicGraph a b S
  let H := G.induce (↑(forestEditRegion a b S T) : Set V)
  let φ : forestShapeGraph t ≃g H := ⟨e,fun {i j}=> (hA i j).symm⟩
  let f : ForestPosition t ↪ V := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hg (i : ForestPosition t) : (forestShapeGraph t).degree i≤d :=
    (forest_chart_degree_mono (forestShapeGraph t) G f (fun i j=>(hA i j).mp) i).trans (hD _)
  obtain ⟨a',b',hC⟩:=forest_edit_region_old_has_two_roots a b S T hNear hNe
  have hR (i : ForestPosition t) : (forestShapeGraph t).Reachable i (e.symm a') ∨
      (forestShapeGraph t).Reachable i (e.symm b') := by
    have transfer (x) (h : H.Reachable (e i) x) :
        (forestShapeGraph t).Reachable i (e.symm x) := by
      have hh : (forestShapeGraph t).Reachable (e.symm (e i)) (e.symm x) := h.map φ.symm.toHom
      rwa [e.symm_apply_apply] at hh
    exact (hC (e i)).imp (transfer _) (transfer _)
  exact (forest_shape_width_from_degree t d hg).trans
    (max_le_max_right d (forest_chart_top_width_two t _ _ hR))

end
end JSP960.CriticalQuery.Predictable

