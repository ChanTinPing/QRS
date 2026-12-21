module

public import ZigzagRepairNextDistance
@[expose] public section

/-! Encode both sizes in a batch as a single collection of blocks. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {G : Graph n} {T : Finset (Label n b)} {U : Finset (Label n (b+1))}
variable {m : ℕ} {s t : Selection n b}

def deck (s : Selection n b) : Menu n := s.1.image Subtype.val ∪ s.2.image Subtype.val
def listed (G : Graph n) (b : ℕ) := deck (b:=b) (Large.robust G b,seen G (b+1))

theorem label_size (i : Label n b) : i.val.card = b := (mem_powersetCard.mp i.property).2

theorem in_deck (i : Label n b) : i.val ∈ deck s ↔ i ∈ s.1 := by
  refine ⟨fun a => ?_,fun h => mem_union_left _ (mem_image_of_mem _ h)⟩
  rcases mem_union.mp a with h|h
  · obtain ⟨j,hj,e⟩ := mem_image.mp h
    exact Subtype.ext e ▸ hj
  obtain ⟨j,_,e⟩ := mem_image.mp h
  have u := label_size j
  rw [e,label_size] at u
  omega

theorem in_deck' (i : Label n (b+1)) : i.val ∈ deck s ↔ i ∈ s.2 := by
  refine ⟨fun a => ?_,fun h => mem_union_right _ (mem_image_of_mem _ h)⟩
  rcases mem_union.mp a with h|h
  · obtain ⟨j,_,e⟩ := mem_image.mp h
    have u := label_size j
    rw [e,label_size] at u
    omega
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  exact Subtype.ext e ▸ hj

theorem deck_injective : Function.Injective (deck (n:=n) (b:=b)) := by
  intro s t h
  apply Prod.ext
  · exact Finset.ext fun i => by rw [←in_deck,←in_deck,h]
  exact Finset.ext fun i => by rw [←in_deck',←in_deck',h]

theorem deck_count (s : Selection n b) : (deck s).card = s.1.card + s.2.card := by
  have dis : Disjoint (s.1.image Subtype.val) (s.2.image Subtype.val) := by
    refine disjoint_left.mpr fun A ha hb => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,_,e⟩ := mem_image.mp hb
    have u := label_size k
    rw [e,label_size] at u
    omega
  rw [deck,card_union_of_disjoint dis,card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ Subtype.val_injective]

theorem residue_deck (s : Selection n b) : residue (deck s) = left s.1 s.2 := by
  rw [residue,cover,deck,union_biUnion,image_biUnion,image_biUnion]
  rfl

theorem deck_sizes {A : Block n} (h : A ∈ deck s) : A.card = b ∨ A.card = b+1 := by
  rcases mem_union.mp h with a|a <;> obtain ⟨i,_,rfl⟩ := mem_image.mp a
  · exact Or.inl (label_size i)
  exact Or.inr (label_size i)

theorem deck_dis (ha : Tilt.allowed m s.1 s.2) : ((deck s) : Set (Block n)).PairwiseDisjoint id := by
  have cross (i : Label n b) (hi : i ∈ s.1) (j : Label n (b+1)) (hj : j ∈ s.2) : Disjoint i.val j.val :=
    ha.2.2.2.2.mono (subset_biUnion_of_mem _ hi) (subset_biUnion_of_mem _ hj)
  intro A hA B hB ne
  rcases mem_union.mp hA with a|a <;> rcases mem_union.mp hB with c|c <;>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a <;> obtain ⟨j,hj,rfl⟩ := mem_image.mp c
  · exact ha.1 i hi j hj (fun e => ne (congrArg Subtype.val e))
  · exact cross _ hi _ hj
  · exact (cross _ hj _ hi).symm
  exact ha.2.2.1 i hi j hj (fun e => ne (congrArg Subtype.val e))

theorem menu_match (hb : 50 ≤ b) (hm : 100*m*(b+1) ≤ n) (h : s ∈ menu G b m) :
    Match (listed G b) b (deck s) := by
  obtain ⟨r,u,ha⟩ := mem_menu h
  refine ⟨union_subset_union (image_mono _ r) (image_mono _ u),deck_dis ha,
    fun A a => by have := deck_sizes a; omega,fun A a => by have := deck_sizes a; omega,?_⟩
  have e : 20*s.1.card*b ≤ n := ha.2.1
  have g := Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left 100 ha.2.2.2.1)
  rw [deck_count]
  nlinarith only [e,g,hm,Nat.mul_le_mul_right s.1.card hb,Nat.zero_le n]

#print axioms menu_match
end Distance

end Response.Zigzag.Replica.FibreRepair
