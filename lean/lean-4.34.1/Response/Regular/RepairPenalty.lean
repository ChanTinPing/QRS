module

public import Response.Regular.RepairSupply
public import Response.Regular.ResidualProfileLight
@[expose] public section

open Finset Response.Regular.SelfClass Response.Regular.Repair
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C] {n : ℕ}

omit [DecidableEq V] in
theorem list_sum (x : StarTape V C (n+1)) :
    (∑ i ∈ wilds x, size x i) = ∑ c, ((hits x c).card:ℝ) := by
  have t (i : V × Fin (n+1)) :
      size x i = ∑ c, if c ∈ Twin.menu (x i.1) then (1:ℝ) else 0 := by
    simp [size]
  simp only [t]
  rw [sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hits]

theorem penalty_sum {x : StarTape V C (n+1)} (ok : viable x)
    {A B : ℝ} (nn : 0 ≤ B)
    (top : ∀ c, ((hits x c).card:ℝ) ≤ A)
    (cap : ∀ c, (∑ v, ∑ j, cost c j (x v)) ≤ B) :
    (∑ i ∈ wilds x, ∑ j ∈ (wilds x).erase i,
      penalty Prod.fst (join x) (wilds x) i j) ≤ Fintype.card C*A*B := by
  have t (i) : (∑ j ∈ (wilds x).erase i, penalty Prod.fst (join x) (wilds x) i j) ≤
      size x i * B := by
    have e (j) (hj : j ∈ (wilds x).erase i) :=
      (penalty_le Prod.fst (join x) (size_one ok) i j (U:=wilds x)).trans
        (load x i j (mem_of_mem_erase hj))
    refine (sum_le_sum e).trans ?_
    rw [sum_comm]
    have z (c) : (∑ j ∈ (wilds x).erase i, cost c j.2 (x j.1)) ≤ B := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => cost_nn c j.2 (x j.1))) ?_
      rw [Fintype.sum_prod_type]
      exact cap c
    exact (sum_le_sum fun c _ => z c).trans_eq (by rw [sum_const,nsmul_eq_mul]; rfl)
  refine (sum_le_sum fun i _ => t i).trans ?_
  rw [← sum_mul,list_sum]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum fun c _ => top c).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])) nn

end Response.Regular.Residual
