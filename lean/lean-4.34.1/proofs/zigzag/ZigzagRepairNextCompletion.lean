module

public import ZigzagRepairNextFeeSum
@[expose] public section

/-! Admissible completions of sparse prescribed placements. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


theorem admissible_of_fee (hp : P ∈ parts V b k) (hm : 0 < M) (fix : fixedSlots V S τ σ)
    (sparse : ∀ D ∈ P, (pinned S τ D).card ≤ 2)
    (cost : (∑ i : P, feeAt S τ H M i.val σ) < 1) :
    admissible H (rename σ.symm P) M := by
  have f (i : P) := fee_bounds (H:=H) fix (sparse _ i.property) hm
  have pos (i : P) : 0 ≤ feeAt S τ H M i.val σ := le_trans (by positivity) (f i).2
  constructor
  · have u := (sum_le_sum (s:=univ) (fun i _ => (f i).2)).trans cost.le
    rw [←sum_div,←Nat.cast_sum,div_le_iff₀ (by positivity),one_mul] at u
    rw [moved_count hp]
    exact Nat.cast_le.mp u
  intro U hu
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hu
  let i : P := ⟨D,hD⟩
  have e := ((f i).1.trans (single_le_sum (fun r _ => pos r) (mem_univ i))).trans_lt cost
  change (holeColumn H i.val σ).card ≤ 1
  by_contra bad
  rw [crowded,ite_eq_right bad] at e
  exact lt_irrefl _ e

theorem completion_lower (hp : P ∈ parts V b k) (hv : H ⊆ inside V) (hs : S ⊆ V)
    (τ : Equiv.Perm V) (sparse : ∀ D ∈ P, (S ∩ D.image (move τ.symm)).card ≤ 2)
    (hd : Degree H d) (dn : 0 ≤ d) (hn : 0 < V.card-S.card) (hm : 0 < M) :
    (1 - finishError b k S.card H.card (V.card-S.card) M d)*((V.card-S.card).factorial:ℝ) ≤
      ((univ.filter fun σ => fixedSlots V S τ σ ∧ admissible H (rename σ.symm P) M).card:ℝ) := by
  let F (σ : Equiv.Perm V) := ∑ i : P, feeAt S τ H M i.val σ
  let good (σ : Equiv.Perm V) := admissible H (rename σ.symm P) M
  have u (σ : Equiv.Perm V) (hσ : σ ∈ optionsAt S τ) :
      1 ≤ (if good σ then (1:ℝ) else 0) + F σ := by
    have a := (mem_filter.mp hσ).2
    split
    · refine le_add_of_nonneg_right (sum_nonneg fun i _ => ?_)
      exact le_trans (by positivity) (fee_bounds a (sparse _ i.property) hm).2
    rename_i bad
    rw [zero_add]
    exact not_lt.mp fun e => bad (admissible_of_fee hp hm a sparse e)
  have e := sum_le_sum u
  have c : (optionsAt S τ).card = (V.card-S.card).factorial := fixed_count hs τ
  rw [sum_const,nsmul_eq_mul,mul_one,c,sum_add_distrib,sum_boole] at e
  have eq : (optionsAt S τ).filter good =
      univ.filter (fun σ => fixedSlots V S τ σ ∧ admissible H (rename σ.symm P) M) := by
    ext
    simp only [optionsAt,mem_filter,mem_univ,true_and,good]
  rw [eq] at e
  have t := fee_total hp hv hs τ sparse hd dn hn M
  unfold F at e
  linarith only [e,t]

#print axioms completion_lower
end Response.Zigzag.Replica.FibreRepair.Transition