module

public import ZigzagRepairNextMidRange
@[expose] public section

/-! Summing reciprocal binomial costs over all attainable intersections. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

theorem sum_by_card {α : Type} (P : Finset α) (F : Finset α → ℝ)
    {K : ℝ} (bound : ∀ T ⊆ P, (P.card.choose T.card:ℝ) * F T ≤ K) :
    ∑ T ∈ P.powerset, F T ≤ (P.card+1:ℝ)*K := by
  have h := sum_fiberwise_of_maps_to (s:=P.powerset) (t:=range (P.card+1)) (g:=Finset.card)
    (fun T hT => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hT)))) F
  rw [←h]
  have q (t : ℕ) (ht : t ∈ range (P.card+1)) :
      ∑ T ∈ P.powerset.filter (fun T => T.card = t), F T ≤ K := by
    have e : P.powerset.filter (fun T => T.card = t) = P.powersetCard t := by
      ext T; simp only [mem_filter,mem_powerset,mem_powersetCard]
    rw [e]
    have c : 0 < (P.card.choose t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos
      (Nat.le_of_lt_succ (mem_range.mp ht)))
    apply (mul_le_mul_iff_right₀ c).mp
    rw [mul_sum]
    refine (sum_le_sum (g:=fun _ => K) fun T hT => ?_).trans_eq ?_
    · obtain ⟨s,rfl⟩ := mem_powersetCard.mp hT
      exact bound T s
    · rw [sum_const,nsmul_eq_mul,card_powersetCard]
  refine (sum_le_sum q).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]

theorem sum_extractions {α β : Type} [DecidableEq α] (P : Finset α) (Ω : Finset β)
    (f : β → Finset α) (sub : ∀ σ ∈ Ω, f σ ⊆ P)
    (F : β → ℝ) {K : ℝ} (kn : 0 ≤ K)
    (bound : ∀ T ⊆ P, (Ω.filter (fun σ => f σ = T)).Nonempty →
      (P.card.choose T.card:ℝ) * (∑ σ ∈ Ω.filter (fun σ => f σ = T), F σ) ≤ K) :
    ∑ σ ∈ Ω, F σ ≤ (P.card+1:ℝ)*K := by
  have s := sum_fiberwise_of_maps_to (s:=Ω) (t:=P.powerset) (g:=f)
    (fun σ hσ => mem_powerset.mpr (sub σ hσ)) F
  rw [←s]
  refine sum_by_card P _ fun T ht => ?_
  rcases eq_empty_or_nonempty (Ω.filter (fun σ => f σ = T)) with e|e
  · rw [e,sum_empty,mul_zero]
    exact kn
  exact bound T ht e

#print axioms sum_extractions
end Witness

end Response.Zigzag.Replica.FibreRepair
