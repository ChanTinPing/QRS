module

public import ZigzagTransPayCells
public import ZigzagPosMomRow
@[expose] public section

/-! The common free edge count is covered by the corresponding
cell charges, with the withheld edges removed individually. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {Q : Finset (Block n)}

theorem common_cover (hp : Q ∈ parts V b k) (P : Finset (Block n))
    (H : ER.Edges n) (σ : Equiv.Perm V) :
    (internal P ∩ internal (rename σ.symm Q)) \ H ⊆
      (crossCells V P Q σ).biUnion fun c => inside (cellVertices c) \ H := by
  intro e he
  obtain ⟨he,hh⟩ := mem_sdiff.mp he
  obtain ⟨hr,hc⟩ := mem_inter.mp he
  have hV := contained (Slots.legal σ.symm hp) hc
  have hr' : e ∈ internal (restrictRows V P) := by
    rw [restrictRows_internal]
    exact mem_inter.mpr ⟨hr,hV⟩
  obtain ⟨R,hR,er⟩ := mem_biUnion.mp hr'
  obtain ⟨D,hD,ec⟩ := mem_biUnion.mp hc
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hD
  let i : restrictRows V P := ⟨R,hR⟩
  let j : Q := ⟨C,hC⟩
  let r := fun i : restrictRows V P => i.val
  let q := fun j : Q => j.val
  let Y := cellIntersection V r q σ i j
  have f (x : Fin n) (h₁ : x ∈ R) (h₂ : x ∈ C.image (move σ.symm)) : x ∈ Y :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨h₁,restrictRows_subset V P _ hR h₁⟩,
      (allows σ C {x}).mpr (singleton_subset_iff.mpr h₂) _ (mem_singleton_self _)⟩
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp er).1
  obtain ⟨d,g⟩ := mem_product.mp (mem_filter.mp ec).1
  have ne := (mem_filter.mp er).2
  have sz : 2 ≤ Y.card := one_lt_card.mpr ⟨_,f _ a d,_,f _ b g,ne.ne⟩
  let c : CellWitness (restrictRows V P) Q (Fin n) := (i,j,Y)
  have cat : c ∈ cellCatalogue V r :=
    (cellCatalogue_mem V r c).mpr ⟨filter_subset _ _,sz⟩
  exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨cat,rfl⟩,mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨f _ a d,f _ b g⟩,ne⟩,hh⟩⟩

theorem common_le (hp : Q ∈ parts V b k) (P : Finset (Block n))
    (H : ER.Edges n) (σ : Equiv.Perm V) :
    (2:ℝ)^((internal P ∩ internal (rename σ.symm Q)) \ H).card ≤
      cellWeight V (fun i : restrictRows V P => i.val) (fun j : Q => j.val)
        (freeActivity H) σ := by
  unfold cellWeight freeActivity
  simp only [add_comm (1:ℝ),sub_add_cancel,prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (by norm_num) ((card_le_card (common_cover hp P H σ)).trans card_biUnion_le)
#print axioms common_le

end Response.Zigzag.Replica.FibreRepair.Transition
end
