module

public import ZigzagTermDamage
public import ZigzagRepairColour
@[expose] public section

/-! A successful fresh proper term gives an actual colouring with the
measured damage as its only extra-colour cost. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {n b k : ℕ}

theorem repairKernel_support {Y : Finset (Label n b)} {X G : Graph n}
    (h : repairKernel Y X G ≠ 0) :
    seen G b = Y ∧ Disjoint G.val (Zigzag.holes Y) := by
  have hit : G ∈ completions Y ∅ (Zigzag.holes Y) := by
    by_contra miss
    apply h
    simp only [repairKernel, jointMass_zero Y _ _ _ _ _ miss, zero_div]
  exact ⟨(mem_completions.mp hit).1,(mem_completions.mp hit).2.2⟩

theorem chi_le_repaired_append {Y : Finset (Label n b)} {X G : Graph n}
    (h : repairKernel Y X G ≠ 0) (T : Finset (Label n b)) (U : Finset (Label n (b+1)))
    (ht : T ⊆ Y) (hu : U ⊆ seen G (b+1)) (P : Finset (Block n)) (hp : P ∈ parts (left T U) b k)
    (proper : Disjoint X.val (internal P)) :
    chi G ≤ k + T.card + U.card + (damagedInternal Y (internal P) X G).card := by
  obtain ⟨observed,holes⟩ := repairKernel_support h
  refine chi_le_append G _ T U (observed.symm ▸ ht) hu P hp (disjoint_left.mpr ?_)
  intro e he hf
  obtain ⟨hG,notDamaged⟩ := mem_sdiff.mp he
  apply notDamaged
  have free : e ∉ Zigzag.holes Y := fun eh => disjoint_left.mp holes hG eh
  have absent : e ∉ X.val := fun eX => disjoint_left.mp proper eX hf
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hf,free⟩,hG,absent⟩

end Response.Zigzag.Replica.FibreRepair
