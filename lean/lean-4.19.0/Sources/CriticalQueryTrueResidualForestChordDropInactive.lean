module

public import CriticalQueryTrueResidualForestChordDisjointPairProducts
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type*} [DecidableEq I] [DecidableEq V]

/-- Inactive cut pieces have total mass one and can be ignored when
the remaining finite test factors over unions of cut pieces. -/
theorem forest_chart_drop_unused_pieces (C : ForestMarkedChart V X)
    (H : Finset X) (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (p : Option X) (hp : p.elim True (·∈H)) (J : List I) (hJ : J.Nodup)
    (a b : I→V) (K : (V→X)→ℝ)
    (hDis : ∀ x∈J,∀ y∈J,x≠y →
      Disjoint (forestChartPiece C T rank (a x)∪forestChartPiece C T rank (b x))
        (forestChartPiece C T rank (a y)∪forestChartPiece C T rank (b y)))
    (hSupport : ∀ f g,(∀ v∈J.toFinset.biUnion (fun x=>
      forestChartPiece C T rank (a x)∪forestChartPiece C T rank (b x)),f v=g v) → K f=K g)
    (f : V→X) (hf : ∀ v,f v∈H) :
    let S := fun x=>forestChartPiece C T rank (a x)∪forestChartPiece C T rank (b x)
    let U := J.toFinset.biUnion S
    forestChartIntegrate H T.toList (forestChartWeighted C T p K) f =
      forestChartIntegrate H (J.flatMap (fun x=>(S x).toList)) (forestChartWeighted C U p K) f := by
  classical
  dsimp only
  let S := fun x=>forestChartPiece C T rank (a x)∪forestChartPiece C T rank (b x)
  let U := J.toFinset.biUnion S
  let R := T\U
  let E := J.flatMap (fun x=>(S x).toList)
  have hSet : E.toFinset=U := by
    ext v
    simp only [E,U,List.mem_toFinset,List.mem_flatMap,mem_biUnion,mem_toList]
  have hN : E.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _=>(S i).nodup_toList,?_⟩
    exact (List.Pairwise.and_mem.mp hJ).imp (fun {i j} h u hu hu' =>
      have hui : u∈S i := mem_toList.mp hu
      have huj : u∈S j := mem_toList.mp hu'
      disjoint_left.mp (hDis i h.1 j h.2.1 h.2.2) hui huj)
  have hUT : U⊆T := by
    intro v hv
    obtain ⟨i,hi,hv⟩:=mem_biUnion.mp hv
    exact (mem_union.mp hv).elim (fun h=>(mem_filter.mp h).1) (fun h=>(mem_filter.mp h).1)
  have hClone (v w : V) (hv : v∈T) (hp : C.parent v=some w) (hw : w∈U) : v∈U := by
    obtain ⟨j,hj,hw⟩:=mem_biUnion.mp hw
    have he := forest_chart_parent_same_piece C H T rank hC v hv w hp
    refine mem_biUnion.mpr ⟨j,hj,?_⟩
    rcases mem_union.mp hw with hw|hw
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,he.symm.trans (mem_filter.mp hw).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,he.symm.trans (mem_filter.mp hw).2⟩)
  have hCV : C.Valid H R rank := by
    refine ⟨?_,fun i hi=>hC.2 i (mem_sdiff.mp hi).1⟩
    intro v hv w hp
    obtain ⟨hw,hr⟩ := hC.1 v (mem_sdiff.mp hv).1 w hp
    exact ⟨mem_sdiff.mpr ⟨hw,fun h=> (mem_sdiff.mp hv).2 (hClone v w (mem_sdiff.mp hv).1 hp h)⟩,hr⟩
  obtain ⟨L,hL,hLR,hNorm⟩:=forest_chart_piece_normalized C H R rank hCV
  have hNot : List.Disjoint L E := by
    intro v hv he
    have h1 : v∈R := hLR ▸ List.mem_toFinset.mpr hv
    have h2 : v∈U := hSet ▸ List.mem_toFinset.mpr he
    exact (mem_sdiff.mp h1).2 h2
  have hTE : (L++E).toFinset=T := by
    simp only [List.toFinset_append,hLR,hSet,R]
    exact sdiff_union_of_subset hUT
  have hPerm : T.toList.Perm (L++E) :=
    List.perm_of_nodup_nodup_toFinset_eq T.nodup_toList
      (List.nodup_append.mpr ⟨hL,hN,fun a ha b hb h => hNot ha (h.symm ▸ hb)⟩) ((toList_toFinset _).trans hTE.symm)
  change _ = forestChartIntegrate H E (forestChartWeighted C U p K) f
  rw [forest_chart_integrate_perm H T.toList _ hPerm,forest_chart_integrate_append]
  apply forest_chart_integrate_congr H E _ _ _ f hf
  intro g hg
  have hMul : forestChartWeighted C T p K =
      (fun z=>(∏ v∈R,C.factor p z v)*forestChartWeighted C U p K z) := by
    funext z
    unfold forestChartWeighted
    rw [show T=R∪U from (sdiff_union_of_subset hUT).symm,prod_union disjoint_sdiff_self_left]
    ring
  rw [hMul,forest_chart_integrate_mul_right H L _ _ ?_,hNorm p hp g hg,one_mul]
  intro v hv g y
  have hV : v∈R := hLR ▸ List.mem_toFinset.mpr hv
  have hn : v∉U := (mem_sdiff.mp hV).2
  have hP : ∀ i∈U,C.parent i≠some v := by
    intro i hi he
    obtain ⟨j,hj,hi⟩:=mem_biUnion.mp hi
    have hParentRoot := forest_chart_parent_same_piece C H T rank hC i (hUT (mem_biUnion.mpr ⟨j,hj,hi⟩)) v he
    apply hn
    apply mem_biUnion.mpr
    refine ⟨j,hj,?_⟩
    have hvT := (mem_sdiff.mp hV).1
    rcases mem_union.mp hi with hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨hvT,hParentRoot.trans (mem_filter.mp hi).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvT,hParentRoot.trans (mem_filter.mp hi).2⟩)
  have hne (i : V) (hi : i∈U) : i≠v := fun he=>hn (he ▸ hi)
  unfold forestChartWeighted
  rw [hSupport _ _ (fun i hi=>Function.update_of_ne (hne i hi) _ _)]
  congr 1
  exact prod_congr rfl (fun i hi=>forest_chart_factor_update_off C p g i v y (hne i hi) (hP i hi))
end
end JSP960.CriticalQuery.FixedSample
