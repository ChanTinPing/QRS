module

public import ZigzagTransExtra
@[expose] public section

/-! Cancel the common conditioning event exactly. Upper estimates
are available without a condition on the nongeneric forced list.
The lower estimate uses only its small first moment. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


variable {c : ℕ} {U : Finset (Block n)} {D : Block n} {x : Fin n}
  {s l : Label n (c+1)}

variable {Z : Finset (Label n (c+1))} {t : EdgeField n} {r : ℝ}

theorem pay_denominator {G : Graph n} (hb : 2 ≤ b) (hn : b ≤ n)
    (hf : F ⊆ ER.pairs n) (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) :
    base (seen G b) F t * exp (-noForcePay (seen G b) F) ≤ avoid (seen G b) ∅ t := by
  apply avoidance_lower nn lim (empty_subset _)
  · intro i hi
    rw [empty_union]
    exact observed_nz G b i (mem_filter.mp hi).1
  rw [empty_union]
  exact denominator hb hn hf

theorem ratio_upper {G : Graph n} (h : Pack U F c) (hn : c+1 ≤ n)
    (hf : F ⊆ ER.pairs n) (hr : 0 ≤ r)
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) :
    let Y := seen G (c+1)
    avoid Y F t ≤ avoid Y ∅ t *
      exp (noForcePay Y F - (savingFloor Y F r 2 + starCredit Y U F r)) := by
  intro Y
  have hb : 2 ≤ c+1 := by have := h.large; omega
  refine (forced_upper h hr nn lim).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pay_denominator (G := G) hb hn hf nn lim) (exp_pos _).le)
  rw [mul_assoc,← exp_add,sub_eq_add_neg (noForcePay Y F),neg_add_cancel_left]

theorem ratio_lower (h : Pack U F c) (he : extraCost Z U F < 1) (hr : 0 ≤ r)
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) :
    avoid Z ∅ t * exp (savingFloor Z F r 1 - forcedPay Z U F) ≤ avoid Z F t := by
  have hu := (avoid_reduced Z F ∅ t).trans
    (reduced_bound hr nn lim (empty_subset F) (simple Z F))
  refine le_trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le) (le_trans ?_ (forced_lower h he nn lim))
  rw [mul_assoc,← exp_add,sub_eq_add_neg (savingFloor Z F r 1),neg_add_cancel_left]
#print axioms ratio_upper
#print axioms ratio_lower

end Response.Zigzag.Replica.FibreRepair.Transition
end
