module

public import ZigzagShadowDiscard
public import ZigzagRepairNextProjection
@[expose] public section

/-! The fresh graph restricted to an ordered residual vertex set. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Shadow
open Residue
variable {n x : ℕ} {V : Block n}

def vertex (h : V.card = x) : Fin x ↪o Fin n := V.orderEmbOfFin h

def edge (h : V.card = x) : (Fin x × Fin x) ↪ (Fin n × Fin n) :=
  Function.Embedding.prodMap (vertex h).toEmbedding (vertex h).toEmbedding

theorem edge_legal (h : V.card = x) (e : Fin x × Fin x) :
    edge h e ∈ ER.pairs n ↔ e ∈ ER.pairs x := by
  simp only [ER.pairs,mem_filter,mem_univ,true_and]
  exact (vertex h).lt_iff_lt

def project (h : V.card = x) (X : Graph n) : Graph x :=
  ⟨univ.filter (fun e => edge h e ∈ X.val),mem_powerset.mpr (fun e he =>
    (edge_legal h e).mp (mem_powerset.mp X.property (mem_filter.mp he).2))⟩

theorem mem_project (h : V.card = x) (X : Graph n) (e : Fin x × Fin x) :
    e ∈ (project h X).val ↔ edge h e ∈ X.val := by
  simp only [project,mem_filter,mem_univ,true_and]

theorem vertex_mem (h : V.card = x) (i : Fin x) : vertex h i ∈ V :=
  orderEmbOfFin_mem _ _ _

theorem vertices (h : V.card = x) : univ.map (vertex h).toEmbedding = V := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact vertex_mem h j
  rw [card_map,card_univ,Fintype.card_fin,h]

theorem inner (h : V.card = x) (U : Block x) :
    (inside U).map (edge h) = inside (U.map (vertex h).toEmbedding) := by
  ext ⟨i,j⟩
  constructor
  · intro hh
    obtain ⟨⟨s,t⟩,he,heq⟩ := mem_map.mp hh
    rw [← heq]
    obtain ⟨hu,ht⟩ := mem_filter.mp he
    obtain ⟨hs,hu'⟩ := mem_product.mp hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_map.mpr ⟨s,hs,rfl⟩,
      mem_map.mpr ⟨t,hu',rfl⟩⟩,(vertex h).strictMono ht⟩
  intro hh
  obtain ⟨hu,ht⟩ := mem_filter.mp hh
  obtain ⟨hs,hu'⟩ := mem_product.mp hu
  obtain ⟨s,hs',es⟩ := mem_map.mp hs
  obtain ⟨t,ht',et⟩ := mem_map.mp hu'
  change (vertex h) s = i at es
  change (vertex h) t = j at et
  subst i j
  exact mem_map.mpr ⟨(s,t),mem_filter.mpr ⟨mem_product.mpr ⟨hs',ht'⟩,
    (vertex h).lt_iff_lt.mp ht⟩,rfl⟩

theorem edge_image (h : V.card = x) : (ER.pairs x).map (edge h) = inside V := by
  have he : ER.pairs x = inside univ := by ext; simp [inside,ER.pairs]
  rw [he,inner,vertices]

#print axioms edge_image
#print axioms mem_project
end Response.Zigzag.Replica.Shadow
