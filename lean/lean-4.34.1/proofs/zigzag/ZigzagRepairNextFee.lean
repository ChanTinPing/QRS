module

public import ZigzagRepairNextExtra
public import ZigzagRepairNextCrowded
@[expose] public section

/-! A per-column charge. It pays for a second hole as well as the
global cardinality cutoff. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


def feeAt (S : Block n) (τ : Equiv.Perm V) (H : ER.Edges n) (M : ℕ)
    (D : Block n) (σ : Equiv.Perm V) : ℝ :=
  if (pinned S τ D).Nonempty then
    ((holeColumn (H \ inside S) D σ).card:ℝ) + 1/M
  else crowded H D σ + (holeColumn H D σ).card/(M:ℝ)

theorem new_holes (fix : fixedSlots V S τ σ) :
    (holeColumn H D σ).card ≤ (holeColumn (H \ inside S) D σ).card +
      (inside (pinned S τ D)).card := by
  have h : holeColumn H D σ ⊆ holeColumn (H \ inside S) D σ ∪ inside (pinned S τ D) := by
    intro e he
    obtain ⟨a,b⟩ := mem_inter.mp he
    by_cases h : e ∈ inside S
    · apply mem_union_right
      rw [←pinned_stable fix,inside_inter]
      exact mem_inter.mpr ⟨h,a⟩
    exact mem_union_left _ (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,h⟩⟩)
  exact (card_le_card h).trans (card_union_le _ _)

theorem fee_bounds (fix : fixedSlots V S τ σ) (low : (pinned S τ D).card ≤ 2) (hm : 0 < M) :
    crowded H D σ ≤ feeAt S τ H M D σ ∧
      ((holeColumn H D σ).card:ℝ)/M ≤ feeAt S τ H M D σ := by
  unfold feeAt
  split
  · have h := new_holes (H:=H) (D:=D) fix
    have u : (inside (pinned S τ D)).card ≤ 1 := by
      rw [inside_size]
      interval_cases z : (pinned S τ D).card <;> decide
    constructor
    · unfold crowded
      split
      · positivity
      exact le_add_of_le_of_nonneg (by exact_mod_cast
        (show 1 ≤ (holeColumn (H \ inside S) D σ).card by omega)) (by positivity)
    · have e : ((holeColumn H D σ).card:ℝ) ≤ (holeColumn (H \ inside S) D σ).card+1 := by
        exact_mod_cast (show (holeColumn H D σ).card ≤ (holeColumn (H \ inside S) D σ).card+1 by omega)
      refine (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (M:ℝ))).trans ?_
      rw [add_div]
      exact add_le_add_left (div_le_self (by positivity) (by exact_mod_cast hm)) _
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by unfold crowded; split <;> norm_num)⟩

theorem neutral_empty (fix : fixedSlots V S τ σ) (zero : pinned S τ D = ∅) :
    holeColumn H D σ = holeColumn (H \ inside S) D σ := by
  refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl sdiff_subset)
  intro e he
  obtain ⟨a,b⟩ := mem_inter.mp he
  refine mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,?_⟩⟩
  intro h
  have z : e ∈ inside (pinned S τ D) := by
    rw [←pinned_stable fix,inside_inter]
    exact mem_inter.mpr ⟨h,a⟩
  rw [zero] at z
  exact notMem_empty _ ((mem_product.mp (mem_filter.mp z).1).1)

#print axioms fee_bounds
end Response.Zigzag.Replica.FibreRepair.Transition