module

public import Response.Regular.TwoMarks
public import Mathlib.Data.Finset.Powerset
@[expose] public section

open Finset Real
noncomputable section
namespace Response.Regular

theorem support_subsets {V : Type} [DecidableEq V] (u : Finset V) (s : ℕ) :
    ((u.powersetCard s).card:ℝ) * (s:ℝ)^s ≤ (exp 1 * u.card)^s := by
  by_cases z : u.card = 0
  · rw [card_powersetCard,z]
    cases s <;> simp
  let t := (s:ℝ)/u.card
  have nt : 0 ≤ t := by unfold t; positivity
  have p : 0 < (u.card:ℝ) := by positivity
  have b : ((u.powersetCard s).card:ℝ) * t^s ≤ exp (s:ℝ) := by
    calc
      _ = ∑ a ∈ u.powersetCard s, t^a.card := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun _ ha => by rw [(mem_powersetCard.mp ha).2]
      _ ≤ ∑ a ∈ u.powerset, t^a.card := sum_le_sum_of_subset_of_nonneg
        (fun _ ha => mem_powerset.mpr (mem_powersetCard.mp ha).1) (fun _ _ _ => by positivity)
      _ = (1+t)^u.card := by
        simpa using (prod_one_add (f:=fun _ => t) u).symm
      _ ≤ (exp t)^u.card := pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact add_one_le_exp t) _
      _ = _ := by rw [← exp_natCast_mul]; unfold t; rw [mul_div_cancel₀ _ p.ne']
  unfold t at b
  rw [div_pow,← mul_div_assoc] at b
  rw [mul_pow,← exp_natCast_mul,mul_one]
  exact (div_le_iff₀ (pow_pos p _)).mp b

end Response.Regular
