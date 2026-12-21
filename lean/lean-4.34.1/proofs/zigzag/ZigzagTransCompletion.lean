module

public import ZigzagTransExposed
@[expose] public section

/-! Conditional upper bound for the hole-tilted admissible
placement law given an arbitrary prescribed set of slots. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}


theorem admissible.mono {M : ℕ} (a : admissible H P M) (h : E ⊆ H) : admissible E P M :=
  ⟨(card_le_card (inter_subset_inter Subset.rfl h)).trans a.1,
    fun D hd => (card_le_card (inter_subset_inter Subset.rfl h)).trans (a.2 D hd)⟩

theorem completion (hp : P ∈ parts V b k) (hs : S ⊆ V) (τ : Equiv.Perm V)
    (Ω : Finset (Equiv.Perm V)) (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    {M : ℕ} (ha : ∀ σ ∈ Ω, admissible H (rename σ.symm P) M)
    (hm : 0 < m) (short : m + 2*M ≤ V.card-S.card) {d : ℝ} (hd : Degree H d) :
    (∑ σ ∈ Ω, (2:ℝ)^(internal (rename σ.symm P) ∩ H).card) ≤
      (V.card-S.card).factorial * exp (markCost P b m S (H ∩ inside V) d) *
        (2:ℝ)^exposed (rename τ.symm P) S H := by
  let W := opened V S H
  have sub : W ⊆ H := sdiff_subset.trans inter_subset_left
  have hv : W ⊆ inside V := sdiff_subset.trans inter_subset_right
  have dis : Disjoint W (inside S) := sdiff_disjoint
  have h := placement_sum hp hs hv τ Ω fix (fun σ h => (ha σ h).mono sub) hm short
  have hh := total_markCost hp τ hv dis (hd.mono sub) m
  have cost : markCost P b m S W d ≤ markCost P b m S (H ∩ inside V) d :=
    add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (show W ⊆ H ∩ inside V from sdiff_subset))) (by positivity)) le_rfl
  have hσ (σ) (hσ : σ ∈ Ω) : (2:ℝ)^(internal (rename σ.symm P) ∩ H).card =
      2^(internal (rename σ.symm P) ∩ W).card * 2^exposed (rename τ.symm P) S H := by rw [exposure_count hp (fix σ hσ),pow_add]
  rw [sum_congr rfl hσ,← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (hh.trans cost)) (by positivity))) (by positivity)
#print axioms completion

end Response.Zigzag.Replica.FibreRepair.Transition
end
