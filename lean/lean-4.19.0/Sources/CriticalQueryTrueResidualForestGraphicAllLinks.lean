module

public import CriticalQueryTrueResidualForestGraphicFeasible
public import CriticalQueryTrueResidualForestRankTwoFromColor
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E]

theorem forest_graphic_rank_two_negative
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ i,a i≠b i) (m : ℕ) (hm : Fintype.card E≤m)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (S : Finset (E⊕Fin m)) (hRank : S.card+2=m)
    (hS : 0<uniformFaceMass (forestCondTop (forestGraphicFeasible a b) (forest_graphic_empty a b) m hm p hp hp1) S) :
    uniformFaceNegative (forestCondTop (forestGraphicFeasible a b) (forest_graphic_empty a b) m hm p hp hp1) m S := by
  classical
  let F := forestGraphicFeasible a b
  let hF : F ∅ := forest_graphic_empty a b
  let hDC := forest_graphic_down_closed a b
  let Q := forestCondTop F hF m hm p hp hp1
  let R := ForestFreeRealSite F m S
  let cmp := (forestGraphicGraph a b S.toLeft).connectedComponentMk
  let cls := fun x : R=>s(cmp (a x.val),cmp (b x.val))
  let candidates := (univ : Finset R).image cls
  let κ := fun x : R=>(⟨cls x,mem_image_of_mem _ (mem_univ _)⟩ : ↥candidates)
  have hFs : F S.toLeft :=
    ((forest_lift_supported_face_iff F m hDC hm _ (edge_product_conditioned_positive F hF p hp hp1) S).mp hS).2
  refine forest_rank_two_negative_of_parallel_chart F hF hDC m hm p hp hp1 S hRank hS κ ?_ ?_
  · have hC1 : Fintype.card (↥candidates)≤Fintype.card R := by
      rw [Fintype.card_coe]
      unfold candidates
      exact card_image_le.trans_eq (by simp)
    have hCardR : Fintype.card R≤m-S.toLeft.card := by
      let Z := (univ : Finset E).filter (fun x=>Sum.inl x∉S ∧ F (insert x S.toLeft))
      have hEq : Fintype.card R=Z.card := Fintype.card_subtype _
      have hZ : Z⊆univ\S.toLeft := by
        intro x hx
        exact mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_filter.mp hx).2.1 (mem_toLeft.mp h)⟩
      rw [hEq]
      have h := card_le_card hZ
      rw [card_sdiff (subset_univ _),card_univ] at h
      exact h.trans (Nat.sub_le_sub_right hm _)
    exact hC1.trans hCardR
  · intro x y hxy
    let I : E→Finset E→Finset E := @Insert.insert E (Finset E)
      (@Finset.instInsert E (fun a b=>Classical.propDecidable (a=b)))
    have hIeq (z : E) (T : Finset E) : I z T=insert z T := by
      ext j
      change j∈I z T ↔ _
      unfold I
      simp only [mem_insert]
    have hi : F (I x.val S.toLeft) := (hIeq x.val S.toLeft).symm ▸ x.property.2
    have hj : F (I y.val S.toLeft) := (hIeq y.val S.toLeft).symm ▸ y.property.2
    have hM := forest_graphic_same_component_edge_pair a b hI hNe S.toLeft hFs x.val y.val
      (fun h=>x.property.1 (mem_toLeft.mp h)) (fun h=>y.property.1 (mem_toLeft.mp h))
      (fun h=>hxy (Subtype.ext h)) hi hj
    change F (I y.val (I x.val S.toLeft)) ↔ cls x≠cls y at hM
    rw [hIeq,hIeq] at hM
    have hE : cls x=cls y ↔ κ x=κ y := ⟨fun h=>Subtype.ext h,fun h=>congrArg (fun z : ↥candidates=>z.val) h⟩
    exact hM.trans (not_congr hE)

theorem forest_graphic_every_link_negative
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ i,a i≠b i) (m : ℕ) (hm : Fintype.card E≤m)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (S : Finset (E⊕Fin m)) (hRank : S.card+2≤m)
    (hS : 0<uniformFaceMass (forestCondTop (forestGraphicFeasible a b) (forest_graphic_empty a b) m hm p hp hp1) S) :
    uniformFaceNegative (forestCondTop (forestGraphicFeasible a b) (forest_graphic_empty a b) m hm p hp hp1) m S := by
  let F := forestGraphicFeasible a b
  let hF : F ∅ := forest_graphic_empty a b
  let hDC := forest_graphic_down_closed a b
  let q := edgeProductConditionedLaw F hF p hp hp1
  let Q := forestCondTop F hF m hm p hp hp1
  have hr : ∀ T,0<Q.mass T→T.card=m := forest_lift_top_flat_supported_rank F m (forestPolarizedLift F m hm q)
  apply uniform_face_garland_from_codim_two Q m hr _ _ S hRank hS
  · exact forest_graphic_rank_two_negative a b hI hNe m hm p hp hp1
  · intro T hT _
    exact forest_lift_faces_link_connected F m hDC hm q (edge_product_conditioned_positive F hF p hp hp1) T hT

end
end JSP960.CriticalQuery.Predictable
