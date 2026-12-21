module

public import ERAddition
public import ERHistoryFactory
@[expose] public section

/-! The finite history construction and the physical single-pool
comparison leave only the public average of the calibrated read cost. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Real Filter Response.ER Macro
open scoped Classical Topology

variable {k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)
    (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k))

include size hl hw in
theorem tree_addition (D : ℕ → ℕ) :
    Addition hd (reversal hd hk D) (population hd hk D) := by
  let H := chosen hd hk D
  let S := fun l => stars hk (H l).ν (H l).U (H l).build
  refine addition_of_stock hd _ _
    (fun l => Stock.involutive hd (S l) Prod.swap (fun _ => rfl)) ?_
    (fun l => Stock.positive hd (S l))
  filter_upwards [chosen_exact hd hk size hl hw D] with l good
  exact Stock.symmetric hd (S l) Prod.swap
    (WordKernel.symmetric hk (H l).ν (H l).U hd (H l).build good.2)

include size hl hw in
theorem repair_of_billing [NeZero k] (D : ℕ → ℕ)
    (bill : Billing hd (reversal hd hk D) (population hd hk D)) : RawRepair k d :=
  repair_of_tree hd hk size hl hw D
    (marked_of_billing_addition hd _ _ bill (tree_addition hd hk size hl hw D))

#print axioms tree_addition
#print axioms repair_of_billing
end Response.ERLower.WordKernel
