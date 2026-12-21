module

public import ZigzagSparsePlacementMain
public import ZigzagHighPairMarkAsymptotic
@[expose] public section

/-! Identify coincidence and overlap statistics of the true top
placements with the slot statistics. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x : ℕ}

theorem topMatches_eq_inter_rename (V : Finset (Fin x)) (P Q : Finset (Finset (Fin x))) (σ : Equiv.Perm V) :
    topMatches V P Q σ = P ∩ Slots.rename σ.symm Q := by
  ext D
  simp only [topMatches,mem_filter,mem_inter,Slots.rename,mem_image]
  refine and_congr_right fun _ => ⟨fun h => ⟨D.image (Slots.move σ),h,Slots.reverse_block σ D⟩,?_⟩
  rintro ⟨E,hE,rfl⟩
  have e : (E.image (Slots.move σ.symm)).image (Slots.move σ) = E := by
    simpa only [Equiv.symm_symm] using Slots.reverse_block (V:=V) σ.symm E
  rw [e]
  exact hE

theorem rename_pairwiseDisjoint (V : Finset (Fin x)) (P : Finset (Finset (Fin x))) (σ : Equiv.Perm V)
    (pd : (P : Set (Finset (Fin x))).PairwiseDisjoint id) :
    ((Slots.rename σ P : Finset (Finset (Fin x))) : Set (Finset (Fin x))).PairwiseDisjoint id := by
  intro D hD E hE ne
  obtain ⟨D₀,hD₀,rfl⟩ := mem_image.mp hD
  obtain ⟨E₀,hE₀,rfl⟩ := mem_image.mp hE
  refine disjoint_left.mpr fun v hv hu => ?_
  obtain ⟨a,ha,eq⟩ := mem_image.mp hv
  obtain ⟨b,hb,eq'⟩ := mem_image.mp hu
  have same := (Slots.move σ).injective (eq.trans eq'.symm)
  have hd : Disjoint D₀ E₀ := pd hD₀ hE₀ (fun e => ne (congrArg (fun S => S.image (Slots.move σ)) e))
  exact disjoint_left.mp hd ha (same.symm ▸ hb)

theorem rename_size (V : Finset (Fin x)) (P : Finset (Finset (Fin x))) (b : ℕ) (σ : Equiv.Perm V)
    (h : ∀ D ∈ P, D.card = b) : ∀ D ∈ Slots.rename σ P, D.card = b := by
  intro D hd
  obtain ⟨D₀,hD₀,rfl⟩ := mem_image.mp hd
  rw [card_image_of_injective _ (Slots.move σ).injective,h _ hD₀]

theorem rename_card (V : Finset (Fin x)) (P : Finset (Finset (Fin x))) (σ : Equiv.Perm V) :
    (Slots.rename σ P).card = P.card :=
  card_image_of_injective _ (Slots.block_inj σ)

theorem slotOverlap_topVertices {x : ℕ} (V : Finset (Fin x)) (P Q : Finset (Finset (Fin x)))
    (σ : Equiv.Perm V) :
    slotOverlap V (topVertices P) (topVertices Q) σ =
      (topVertices P ∩ topVertices (Slots.rename σ.symm Q)).card := by
  unfold slotOverlap
  congr 1
  ext v
  simp only [mem_filter,mem_inter]
  refine and_congr_right fun _ => ?_
  unfold topVertices Slots.rename
  simp only [mem_biUnion,id_eq]
  constructor
  · rintro ⟨D,hD,h⟩
    exact ⟨D.image (Slots.move σ.symm),mem_image.mpr ⟨D,hD,rfl⟩,mem_image.mpr ⟨Slots.move σ v,h,Slots.move_back σ v⟩⟩
  · rintro ⟨S,hS,ipv⟩
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hS
    obtain ⟨w,hw,e⟩ := mem_image.mp ipv
    have eq : w = Slots.move σ v := by
      have ef := congrArg (Slots.move σ) e
      exact ((by simpa only [Equiv.symm_symm] using Slots.move_back σ.symm w) :
        Slots.move σ (Slots.move σ.symm w) = w).symm.trans ef
    exact ⟨D,hD,eq ▸ hw⟩

end Response.Zigzag.Replica.FibreRepair
