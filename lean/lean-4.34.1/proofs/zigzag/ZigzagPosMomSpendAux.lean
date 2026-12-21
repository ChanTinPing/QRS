module

public import ZigzagRepairNextProjection
@[expose] public section

/-! Repair uses one extra colour for each damaged internal edge.
The signed tilt enters only through the local absence bound. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

variable {K r : ℕ} {T Y₀ : Finset (Label n b)}

theorem spend_aux (Q : Finset (Block n)) (ν : Graph n → ℝ)
    (hp : Q ∈ parts (left T ∅) b k) (small : T ⊆ Y₀)
    (budget : k + T.card ≤ K) (nn : ∀ X, 0 ≤ ν X)
    (support : ∀ X : Graph n, ¬Disjoint X.val (internal Q) → ν X = 0) :
    (∑ X, ν X * graphTest Y₀ (fun H => K+r < chi H) X) ≤
      meanDamage Y₀ (internal Q) ν / ((r:ℝ)+1) := by
  refine le_trans ?_ (damage_tail_le Y₀ (internal Q) ν nn (show (0:ℝ)<r+1 by positivity))
  refine sum_le_sum fun X _ => ?_
  by_cases good : Disjoint X.val (internal Q)
  · apply mul_le_mul_of_nonneg_left _ (nn X)
    unfold graphTest
    apply sum_le_sum
    intro H _
    by_cases zero : repairKernel Y₀ X H = 0
    · simp [zero]
    have hx := chi_le_repaired_append zero T ∅ small (empty_subset _) _ hp good
    rw [card_empty,add_zero] at hx
    split_ifs with bad loss loss
    · exact le_rfl
    · have hlarge : r+1 ≤ (damagedInternal Y₀ (internal Q) X H).card := by
        change chi H ≤ k + T.card + (damagedInternal Y₀ (internal Q) X H).card at hx
        omega
      exact (loss (by exact_mod_cast hlarge)).elim
    · exact repairKernel_nonneg _ _ _
    · exact le_rfl
  simp [support X good]


#print axioms spend_aux

end CountGate

end Response.Zigzag.Replica.FibreRepair
