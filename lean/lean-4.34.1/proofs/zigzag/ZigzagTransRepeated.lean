module

public import ZigzagTransRepeat
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

variable {I J : Type} [Fintype J] [DecidableEq J]


def repeated (key : I → J) (A : Finset I) :=
  (A.image key).filter fun j => 2 ≤ (A.filter fun i => key i = j).card

omit [Fintype J] in
theorem repeated_mem {key : I → J} {A : Finset I} {i k : I} (hi : i ∈ A) (hk : k ∈ A)
    (ne : i ≠ k) (e : key k = key i) : key i ∈ repeated key A := by
  refine mem_filter.mpr ⟨mem_image_of_mem _ hi,?_⟩
  exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,k,mem_filter.mpr ⟨hk,e⟩,ne⟩

omit [Fintype J] in
theorem repeated_le (key : I → J) (A : Finset I) :
    (repeated key A).card ≤ repetitions key A := by
  have f := sum_fiberwise_of_maps_to (s := A) (t := A.image key) (g := key)
    (fun i hi => mem_image_of_mem key hi) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at f
  apply Nat.le_sub_of_add_le
  rw [← f]
  unfold repeated
  have h (S : Finset J) : S.card = ∑ _ ∈ S, (1:ℕ) := by simp
  rw [h ((A.image key).filter _),sum_filter,h (A.image key),← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have p : 0 < (A.filter (fun k => key k = key i)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  split <;> omega
#print axioms repeated_le

end Response.Zigzag.Replica.FibreRepair.Transition
end
