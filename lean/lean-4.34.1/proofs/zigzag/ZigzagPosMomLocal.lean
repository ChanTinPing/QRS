module

public import ZigzagPosMomLaplace
@[expose] public section

/-! The local score on the common part of two residues. Changing
a bounded set of slots can only affect classes and edges they meet. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {n b : ℕ} {P : Finset (Block n)} {V C : Block n}

def slotHits {I : Type} (B : Finset I) (U : I → Block n) (C : Block n) (σ : Equiv.Perm V) :=
  (B.filter (fun i => (U i).image (Slots.move σ) ⊆ C)).card

theorem slotHits_switch {I : Type} (B : Finset I) (U : I → Block n)
    (hv : ∀ i ∈ B, U i ⊆ V) (C : Block n) (σ τ : Equiv.Perm V) (D : Block n)
    (fixed : ∀ v ∈ V, v ∉ D → Slots.move τ v = v)
    (d : ℕ) (degree : ∀ v, (B.filter (fun i => v ∈ U i)).card ≤ d) :
    slotHits B U C (σ*τ) ≤ slotHits B U C σ + D.card*d := by
  let near (v : Fin n) := B.filter fun i => v ∈ U i
  let seen (ρ : Equiv.Perm V) := B.filter (fun i => (U i).image (Slots.move ρ) ⊆ C)
  have sub : seen (σ*τ) ⊆ seen σ ∪ D.biUnion near := by
    intro i hi
    obtain ⟨ib,t⟩ := mem_filter.mp hi
    by_cases hit : ∃ v ∈ D, v ∈ U i
    · obtain ⟨v,hv,vi⟩ := hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨ib,vi⟩⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨ib,?_⟩)
    intro v h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have xv := hv i ib hx
    have ex : τ ⟨x,xv⟩ = ⟨x,xv⟩ :=
      Subtype.ext ((Slots.on_set τ xv).symm.trans (fixed x xv (fun hd => hit ⟨x,hd,hx⟩)))
    have eq : Slots.move σ x = Slots.move (σ*τ) x := by
      rw [Slots.on_set σ xv,Slots.on_set _ xv,Equiv.Perm.mul_apply,ex]
    rw [eq]
    exact t (mem_image_of_mem _ hx)
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
  exact (sum_le_sum (fun v _ => degree v)).trans_eq (by rw [sum_const,smul_eq_mul])

theorem slotHits_edges (P : Finset (Block n)) (pd : (P : Set (Block n)).PairwiseDisjoint id)
    (C : Block n) (σ : Equiv.Perm V) :
    slotHits (internal P) Hazard.ends C σ =
      (internal (Slots.rename σ P) ∩ inside C).card := by
  let D := C.image (Slots.move σ.symm)
  have inD (x : Fin n) : x ∈ D ↔ Slots.move σ x ∈ C := by
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      rwa [show Slots.move σ (Slots.move σ.symm v) = v by
        simpa only [Equiv.symm_symm] using Slots.move_back σ.symm v]
    exact fun h => mem_image.mpr ⟨_,h,Slots.move_back σ x⟩
  have eq : (internal P).filter (fun e => (Hazard.ends e).image (Slots.move σ) ⊆ C) =
      internal P ∩ inside D := by
    ext e
    simp only [mem_filter,mem_inter,inside,mem_product,Hazard.ends,image_insert,image_singleton,
      insert_subset_iff,singleton_subset_iff,inD]
    exact ⟨fun h => ⟨h.1,h.2,(mem_filter.mp (internal_legal P h.1)).2⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have commute : restrictRows C (Slots.rename σ P) = Slots.rename σ (restrictRows D P) := by
    have e (B : Block n) : B.image (Slots.move σ) ∩ C = (B ∩ D).image (Slots.move σ) := by
      ext x
      constructor
      · intro h
        obtain ⟨s,t⟩ := mem_inter.mp h
        obtain ⟨v,hv,rfl⟩ := mem_image.mp s
        exact mem_image.mpr ⟨v,mem_inter.mpr ⟨hv,(inD v).mpr t⟩,rfl⟩
      · intro h
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hv).1,(inD v).mp (mem_inter.mp hv).2⟩
    unfold restrictRows Slots.rename
    rw [image_image,image_image]
    exact image_congr (fun B _ => e B)
  rw [slotHits,eq,← restrictRows_internal,← restrictRows_internal,commute,
    internal_rename_card _ σ (restrictRows_disjoint D P pd)]

theorem slotHits_top (P : Finset (Block n)) (b : ℕ) (C : Block n) (σ : Equiv.Perm V) :
    slotHits (topBlocks P b) id C σ = (containedTop (Slots.rename σ P) C b).card := by
  rw [containedTop,topBlocks_rename,Slots.rename,filter_image,
    card_image_of_injective _ (Slots.block_inj σ)]
  rfl

#print axioms slotHits_edges
#print axioms slotHits_switch

end Response.Zigzag.Replica.FibreRepair
