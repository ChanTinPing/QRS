module

public import CriticalQueryReferenceERTriangleGeometry
@[expose] public section

/-! Two hidden replicas share exactly the masked edges. A triangle
that is fully visible is counted once, not twice. -/
namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

abbrev MaskedLayers (M : Finset (Finset V)) := ↥M ⊕ (Bool × {e : Finset V // e∉M})

def maskedLayerEdge (M : Finset (Finset V)) (i : Bool) (e : Finset V) : MaskedLayers M :=
  if h : e∈M then Sum.inl ⟨e,h⟩ else Sum.inr (i,⟨e,h⟩)

def maskedLayerOriginal (M : Finset (Finset V)) : MaskedLayers M → Finset V
  | .inl e=>e.val
  | .inr (_,e)=>e.val

theorem masked_layer_original_edge (M : Finset (Finset V)) (i : Bool) (e : Finset V) :
    maskedLayerOriginal M (maskedLayerEdge M i e)=e := by unfold maskedLayerEdge; split <;> rfl

theorem masked_layer_edge_injective (M : Finset (Finset V)) (i : Bool) :
    Function.Injective (maskedLayerEdge M i) := by
  intro e f h
  simpa only [masked_layer_original_edge] using congrArg (maskedLayerOriginal M) h

def maskedLayerTriangle (M : Finset (Finset V)) (i : Bool×Finset V) : Finset (MaskedLayers M) :=
  (triangleMask i.2).image (maskedLayerEdge M i.1)

def maskedVisibleTriangleRoster (R M : Finset (Finset V)) : Finset (Finset V) :=
  R.filter (fun t=>triangleMask t⊆M)

def maskedTwoTriangleRoster (R : Finset V) (M : Finset (Finset V)) : Finset (Bool × Finset V) :=
  (univ ×ˢ triangleRoster R).filter (fun i=>i.1=false ∨ ¬triangleMask i.2⊆M)

def maskedLayerTriangleNeighbors (R : Finset V) (i : Bool×Finset V) : Finset (Bool×Finset V) :=
  (univ ×ˢ insert i.2 (triangleNbrs R i.2)).erase i

theorem masked_layer_triangle_card {R : Finset V} (M : Finset (Finset V))
    (i : Bool×Finset V) (hi : i.2∈triangleRoster R) :
    (maskedLayerTriangle M i).card=3 := by
  unfold maskedLayerTriangle
  rw [card_image_of_injective _ (masked_layer_edge_injective M i.1),triangleMask_card hi]

theorem masked_layer_triangle_original (M : Finset (Finset V)) (i : Bool×Finset V) :
    (maskedLayerTriangle M i).image (maskedLayerOriginal M)=triangleMask i.2 := by
  unfold maskedLayerTriangle
  rw [image_image]
  have he : maskedLayerOriginal M ∘ maskedLayerEdge M i.1=id := funext (masked_layer_original_edge M i.1)
  rw [he,image_id]

theorem masked_layer_distinct_triangles_disjoint {R : Finset V} (M : Finset (Finset V))
    (i j : Bool×Finset V) (hj : j.2∈triangleRoster R) (hne : j≠i)
    (h : j∉maskedLayerTriangleNeighbors R i) :
    Disjoint (maskedLayerTriangle M i) (maskedLayerTriangle M j) := by
  apply disjoint_left.mpr
  intro e he he'
  have hI : maskedLayerOriginal M e∈triangleMask i.2 := by
    rw [←masked_layer_triangle_original M i]
    exact mem_image_of_mem _ he
  have hJ : maskedLayerOriginal M e∈triangleMask j.2 := by
    rw [←masked_layer_triangle_original M j]
    exact mem_image_of_mem _ he'
  apply h
  apply mem_erase.mpr
  refine ⟨hne,mem_product.mpr ⟨mem_univ _,?_⟩⟩
  by_cases hE : j.2=i.2
  · exact mem_insert.mpr (Or.inl hE)
  · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hj,hE,fun hd=>(disjoint_left.mp hd hI hJ)⟩))

theorem masked_layer_union_distinct_base {R : Finset V} (M : Finset (Finset V))
    (i j : Bool×Finset V) (hi : i.2∈triangleRoster R)
    (hne : j.2≠i.2) (hN : j∈maskedLayerTriangleNeighbors R i) :
    5≤(maskedLayerTriangle M i∪maskedLayerTriangle M j).card := by
  have hJ := (mem_product.mp (mem_erase.mp hN).2).2
  have hb : j.2∈triangleNbrs R i.2 := (mem_insert.mp hJ).resolve_left hne
  have h := card_image_le (s:=maskedLayerTriangle M i∪maskedLayerTriangle M j)
    (f:=maskedLayerOriginal M)
  rw [image_union,masked_layer_triangle_original,masked_layer_triangle_original,
    triangleMask_union_of_neighbors hi hb] at h
  exact h

theorem masked_layer_same_base_has_hidden {R : Finset V} (M : Finset (Finset V))
    (i j : Bool×Finset V) (hi : i∈maskedTwoTriangleRoster R M) (hj : j∈maskedTwoTriangleRoster R M)
    (h : j.2=i.2) (hne : j≠i) :
    ∃ e∈triangleMask i.2,e∉M := by
  have hh : j.1≠i.1 := fun h₀=>hne (Prod.ext h₀ h)
  have hNS : ¬triangleMask i.2⊆M := by
    intro hs
    have hI := ((mem_filter.mp hi).2).resolve_right (by push Not; exact hs)
    have hJ := ((mem_filter.mp hj).2).resolve_right (by rw [h]; push Not; exact hs)
    exact hh (hJ.trans hI.symm)
  exact not_subset.mp hNS

theorem masked_layer_union_same_base {R : Finset V} (M : Finset (Finset V))
    (i j : Bool×Finset V) (hi : i∈maskedTwoTriangleRoster R M) (hj : j∈maskedTwoTriangleRoster R M)
    (h : j.2=i.2) (hne : j≠i) :
    4≤(maskedLayerTriangle M i∪maskedLayerTriangle M j).card := by
  have hDiff : j.1≠i.1 := fun hv=>hne (Prod.ext hv h)
  obtain ⟨e,he,hM⟩ := masked_layer_same_base_has_hidden M i j hi hj h hne
  let x := maskedLayerEdge M j.1 e
  have hxJ : x∈maskedLayerTriangle M j := by
    apply mem_image_of_mem
    rwa [h]
  have hxI : x∉maskedLayerTriangle M i := by
    intro hx
    obtain ⟨f,_,hf⟩ := mem_image.mp hx
    have hh : f=e := by simpa only [x,masked_layer_original_edge] using congrArg (maskedLayerOriginal M) hf
    subst f
    change maskedLayerEdge M i.1 e=maskedLayerEdge M j.1 e at hf
    rw [maskedLayerEdge,dite_eq_right hM,maskedLayerEdge,dite_eq_right hM] at hf
    exact hDiff (congrArg Prod.fst (Sum.inr.inj hf)).symm
  have hSub : insert x (maskedLayerTriangle M i)⊆maskedLayerTriangle M i∪maskedLayerTriangle M j := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_right _ hxJ
    · exact mem_union_left _ hu
  have hc := card_le_card hSub
  rw [card_insert_of_notMem hxI,masked_layer_triangle_card M i
    (mem_product.mp (mem_filter.mp hi).1).2] at hc
  exact hc

theorem masked_layer_near_equal_card (R : Finset V) (i : Bool×Finset V) :
    ((maskedLayerTriangleNeighbors R i).filter (fun j=>j.2=i.2)).card≤1 := by
  classical
  have hsub :
      (maskedLayerTriangleNeighbors R i).filter (fun j=>j.2=i.2)⊆{(!i.1,i.2)} := by
    intro j hj
    have hp := (mem_filter.mp hj).2
    have hh := (mem_erase.mp (mem_filter.mp hj).1).1
    have hne : j.1≠i.1 := fun h=>hh (Prod.ext h hp)
    have hb : j.1= !i.1 := by cases hi:i.1 <;> cases hj:j.1 <;> simp_all
    exact mem_singleton.mpr (Prod.ext hb hp)
  exact (card_le_card hsub).trans_eq (card_singleton _)

theorem masked_layer_near_distinct_card {R : Finset V} {i : Bool×Finset V}
    (hi : i.2∈triangleRoster R) :
    ((maskedLayerTriangleNeighbors R i).filter (fun j=>j.2≠i.2)).card≤6*R.card := by
  classical
  have hsub :
      (maskedLayerTriangleNeighbors R i).filter (fun j=>j.2≠i.2)⊆
        (univ : Finset Bool) ×ˢ triangleNbrs R i.2 := by
    intro j hj
    have hJ := mem_product.mp (mem_erase.mp (mem_filter.mp hj).1).2
    exact mem_product.mpr ⟨hJ.1,(mem_insert.mp hJ.2).resolve_left (mem_filter.mp hj).2⟩
  have h := card_le_card hsub
  rw [card_product,card_univ,Fintype.card_bool] at h
  exact h.trans ((Nat.mul_le_mul_left 2 (triangleNbrs_card hi)).trans_eq (by omega))

#print axioms masked_layer_union_same_base
#print axioms masked_layer_near_distinct_card
end
end JSP960.CriticalQuery.Reference
