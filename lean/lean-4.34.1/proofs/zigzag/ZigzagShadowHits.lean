module

public import ZigzagShadowProduct
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Shadow
open Residue
variable {n x b : ℕ} {V : Block n}

def liftLabel (h : V.card = x) (s : Label x b) : Label n b :=
  ⟨s.val.map (vertex h).toEmbedding,mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp s.property).2]⟩⟩

theorem liftLabel_inj (h : V.card = x) : Function.Injective (liftLabel (b:=b) h) := by
  intro s t e
  exact Subtype.ext (Finset.map_injective (vertex h).toEmbedding (congrArg Subtype.val e))

theorem liftLabel_range (h : V.card = x) (b : ℕ) :
    univ.image (liftLabel (b:=b) h) = kept V b := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact vertex_mem h j
  rw [card_image_of_injective _ (liftLabel_inj h),kept_card,card_univ,Zigzag.size,h]

theorem disjoint_map (h : V.card = x) (X : Graph n) (S : ER.Edges x) :
    Disjoint X.val (S.map (edge h)) ↔ Disjoint (project h X).val S := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro hh e he hs
    exact hh ((mem_project h X e).mp he) (mem_map.mpr ⟨e,hs,rfl⟩)
  intro hh e he hs
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hs
  exact hh ((mem_project h X i).mpr he) hi

theorem hits_project (h : V.card = x) (b : ℕ) (X : Graph n) :
    hits (kept V b) X = count b (project h X) := by
  rw [hits,← liftLabel_range h,sum_image (liftLabel_inj h).injOn,miss_sum]
  apply sum_congr rfl
  intro s _
  change Zigzag.miss (inside (s.val.map (vertex h).toEmbedding)) X = _
  rw [← inner]
  simp only [Zigzag.miss,disjoint_map]

#print axioms hits_project
end Response.Zigzag.Replica.Shadow
