module

public import Response.Regular.ResidualLoad
public import Response.Regular.ResidualWeighted
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C] {n : ℕ}

theorem cost_nn (c : C) (i : Fin (n+1)) (y : StarWord C (n+1)) : 0 ≤ cost c i y := by
  have t : 0 ≤ blanks y := sum_nonneg fun _ _ => by split <;> norm_num
  unfold cost
  positivity

theorem light (x : StarTape V C (n+1))
    (h : ∀ c, (∑ v, ∑ j, cost c j (x v)) ≤ ((wilds x).card:ℝ)/4) :
    Light Prod.fst (join x) (wilds x) (size x) := by
  intro i _
  refine (sum_le_sum (s:=wilds x) (load x i)).trans ?_
  rw [sum_comm]
  have z (c) : (∑ j ∈ wilds x, cost c j.2 (x j.1)) ≤ ((wilds x).card:ℝ)/4 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => cost_nn c j.2 (x j.1))) ?_
    rw [Fintype.sum_prod_type]
    exact h c
  refine (sum_le_sum (fun c _ => z c)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,size,mul_comm]

omit [DecidableEq V] in
theorem total_size (x : StarTape V C (n+1)) :
    (∑ i ∈ wilds x, size x i) ≤ (Fintype.card V:ℝ) * ((n+1:ℝ)*Fintype.card C) := by
  have z := sum_le_sum (s:=wilds x) fun i _ =>
    (show size x i ≤ (Fintype.card C:ℝ) from Nat.cast_le.mpr (card_le_univ _))
  rw [sum_const,nsmul_eq_mul] at z
  have t := card_le_univ (wilds x)
  rw [Fintype.card_prod,Fintype.card_fin] at t
  rw [← mul_assoc,← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_mul]
  exact z.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) (Nat.cast_nonneg _))

end Response.Regular.Residual
