module

public import CriticalQueryTrueResidualForestActualEditCharts
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
theorem forest_edit_region_death (a b : E→V) (S : Finset E) (e : E) (he : e∈S)
    (hNe : a e≠b e) (v : V) :
    v∈forestEditRegion a b S (S.erase e) ↔
      (forestGraphicGraph a b S).Reachable v (a e) ∨ (forestGraphicGraph a b S).Reachable v (b e) := by
  have hMono := forest_graphic_monotone a b (erase_subset e S)
  have hBack (u : V) (h : (forestGraphicGraph a b S).Reachable v u) :
      (forestGraphicGraph a b (S.erase e)).Reachable v u ∨
        (forestGraphicGraph a b (S.erase e)).Reachable v (a e) ∨
        (forestGraphicGraph a b (S.erase e)).Reachable v (b e) := by
    have hg := forest_graphic_insert_decidable a b (S.erase e) e
    rw [insert_erase he] at hg
    rw [hg,forest_withEdge_reachable_iff _ _ _ _ _ hNe] at h
    rcases h with h|⟨h,_⟩|⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [forest_edit_region_symmetric]
  have hr := forest_edit_region_insert a b (S.erase e) e (notMem_erase _ _) hNe v
  rw [insert_erase he] at hr
  rw [hr]
  constructor
  · intro h
    exact h.imp (fun h=>h.mono hMono) (fun h=>h.mono hMono)
  · intro h
    rcases h with h|h
    · have hw := hBack _ h
      tauto
    · have hw := hBack _ h
      tauto

theorem forest_edit_footprint_region_card (a b : E→V) (hNe : ∀ i,a i≠b i)
    (p : ℝ) (S T : Finset E) (hPos : 0<edgeHeatBathRate p S T) :
    forestActualEditFootprint a b p S T=((forestEditRegion a b S T).card:ℝ) := by
  classical
  obtain ⟨e,hTouch,hRegion⟩ :
      ∃ e,(∀ C,forestEditTouches a b S T C ↔ a e∈C ∨ b e∈C) ∧
      (∀ v,v∈forestEditRegion a b S T ↔ (forestGraphicGraph a b S).Reachable v (a e) ∨
         (forestGraphicGraph a b S).Reachable v (b e)) := by
    by_cases hB : edgeBirthNeighbor S T
    · obtain ⟨e,he,rfl⟩:=hB
      exact ⟨e,fun C=>forest_edit_touches_birth a b S C e he,forest_edit_region_insert a b S e he (hNe e)⟩
    · by_cases hD : edgeBirthNeighbor T S
      · obtain ⟨e,he,hr⟩:=hD
        have hi : e∈S := by rw [hr]; simp
        have hE : T=S.erase e := by rw [hr,erase_insert he]
        subst T
        exact ⟨e,fun C=>forest_edit_touches_death a b S C e hi,forest_edit_region_death a b S e hi (hNe e)⟩
      · simp [edgeHeatBathRate,hB,hD] at hPos
  let G := forestGraphicGraph a b S
  let ca := G.connectedComponentMk (a e)
  let cb := G.connectedComponentMk (b e)
  let A := forestComponentVertices ca
  let B := forestComponentVertices cb
  have hR : forestEditRegion a b S T=A∪B := by
    ext v
    rw [hRegion,mem_union]
    simp only [A,B,forestComponentVertices,mem_filter,mem_univ,true_and,ConnectedComponent.mem_supp_iff]
    exact or_congr (ConnectedComponent.eq.symm) (ConnectedComponent.eq.symm)
  have hC (C : Finset V) :
      forestActualComponent a b S C ∧ forestEditTouches a b S T C ↔ C=A ∨ C=B := by
    rw [hTouch]
    constructor
    · rintro ⟨⟨c,rfl⟩,h⟩
      simp only [forestComponentVertices,mem_filter,mem_univ,true_and,ConnectedComponent.mem_supp_iff] at h
      exact h.imp (fun h'=>congrArg forestComponentVertices h'.symm)
        (fun h'=>congrArg forestComponentVertices h'.symm)
    · rintro (rfl|rfl)
      · exact ⟨⟨ca,rfl⟩,Or.inl (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
      · exact ⟨⟨cb,rfl⟩,Or.inr (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  have hTerm (C : Finset V) :
      forestActualHit a b p S T C*forestActualComponentSize a b S C=
        if C=A ∨ C=B then (C.card:ℝ) else 0 := by
    by_cases h : C=A ∨ C=B
    · have hc := (hC C).mpr h
      simp [forestActualHit,forestActualComponentSize,h,hPos,hc.1,hc.2]
    · have hc : ¬(forestActualComponent a b S C ∧ forestEditTouches a b S T C) := fun ht=>h ((hC C).mp ht)
      simp [forestActualHit,forestActualComponentSize,h,hPos,hc]
  rw [forestActualEditFootprint,hR]
  simp_rw [hTerm]
  by_cases hAB : A=B
  · simp [hAB]
  · have hD : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro v ha hb
      have ha' : G.connectedComponentMk v=ca := (mem_filter.mp ha).2
      have hb' : G.connectedComponentMk v=cb := (mem_filter.mp hb).2
      exact hAB (congrArg forestComponentVertices (ha'.symm.trans hb'))
    have he (C : Finset V) : (if C=A ∨ C=B then (C.card:ℝ) else 0)=
        (if C=A then (C.card:ℝ) else 0)+(if C=B then (C.card:ℝ) else 0) := by
      by_cases h : C=A
      · have h' : C≠B := by rwa [h]
        simp [h,hAB]
      · simp [h]
    simp_rw [he]
    rw [sum_add_distrib]
    simp [card_union_of_disjoint hD,Nat.cast_add]

end
end JSP960.CriticalQuery.Predictable

