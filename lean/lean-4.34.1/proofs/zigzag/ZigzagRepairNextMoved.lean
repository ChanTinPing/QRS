module

public import ZigzagRepairNextLarge
@[expose] public section

/-! All numerical profile data are invariant under relabelling. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {U V : Block n} {P Q : Finset (Block n)} {upper : Bool}
variable {g m H : ℕ} {D : ℝ}

theorem classes_moved (σ : Equiv.Perm U) (P : Finset (Block n)) (i : ℕ) :
    classes (rename σ P) i = rename σ (classes P i) := topBlocks_rename P σ

theorem points_moved (σ : Equiv.Perm U) (P : Finset (Block n)) :
    points (rename σ P) = points P := by
  unfold points rename
  rw [sum_image (fun _ _ _ _ h => block_inj σ h)]
  exact sum_congr rfl (fun _ _ => card_image_of_injective _ (move σ).injective)

theorem expected_moved (σ : Equiv.Perm U) (P : Finset (Block n)) :
    expectedPartitions b (rename σ P) = expectedPartitions b P := by
  have s : sizeFactor b (rename σ P) = sizeFactor b P := by
    unfold sizeFactor
    simp only [classes_moved,rename_card]
  have k : blockFactor (rename σ P) = blockFactor P := by
    unfold blockFactor rename
    rw [prod_image (fun _ _ _ _ h => block_inj σ h)]
    exact prod_congr rfl (fun _ _ => congrArg classCost (card_image_of_injective _ (move σ).injective))
  rw [expectedPartitions,expectedPartitions,s,k,points_moved]

theorem Profile.moved (p : Profile P b upper) (σ : Equiv.Perm U) :
    Profile (rename σ P) b upper := by
  refine ⟨by rw [points_moved]; exact p.pos,?_,?_,?_,?_,?_,?_⟩
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    rw [card_image_of_injective _ (move σ).injective]
    exact p.cap _ hb
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    rw [card_image_of_injective _ (move σ).injective]
    exact p.low _ hb
  · rw [points_moved,expected_moved]
    exact p.mean
  · rw [classes_moved,points_moved,points_moved]
    exact p.top
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    rw [points_moved,card_image_of_injective _ (move σ).injective]
    exact p.slope _ hb
  rw [points_moved]
  refine le_trans ?_ p.tail
  unfold exponentialBill rename
  rw [sum_image (fun _ _ _ _ h => block_inj σ h)]
  exact sum_le_sum fun _ _ => by rw [card_image_of_injective _ (move σ).injective]

theorem bound_moved (σ : Equiv.Perm U) (P : Finset (Block n)) (d : ℝ) :
    largeBound (rename σ P) b H D d = largeBound P b H D d := by
  rw [largeBound,largeBound,longFactor,longFactor,points_moved,expected_moved,rename_card]

#print axioms Profile.moved
end Witness

end Response.Zigzag.Replica.FibreRepair
