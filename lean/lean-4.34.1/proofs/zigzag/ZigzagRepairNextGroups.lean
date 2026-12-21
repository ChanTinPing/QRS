module

public import ZigzagRepairNextCharge
@[expose] public section

/-! Bound the entire charged catalogue, including all sizes below
the witness size, by an absolute constant. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {u : ℕ} {D : ℝ} {P : Finset (Block n)}

private theorem group_card (P : Finset (Block n)) (u b j : ℕ)
    (size : P.card ≤ n) (cap : ∀ U ∈ P, U.card ≤ b) :
    ((groupCatalogue P u).filter (fun c => c.2.card = j)).card ≤ n*b^j := by
  let sets (U : Block n) := (U.powersetCard j).image (U,·)
  have sub : (groupCatalogue P u).filter (fun c => c.2.card = j) ⊆ P.biUnion sets := by
    rintro ⟨U,S⟩ h
    obtain ⟨hc,card⟩ := mem_filter.mp h
    obtain ⟨hu,hs,_⟩ := mem_groupCatalogue.mp hc
    exact mem_biUnion.mpr ⟨U,hu,mem_image.mpr ⟨S,mem_powersetCard.mpr ⟨hs,card⟩,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine le_trans (sum_le_sum (g:=fun _ => b^j) fun U hU => ?_) ?_
  · unfold sets
    refine card_image_le.trans ?_
    rw [card_powersetCard]
    exact (Nat.choose_le_pow U.card j).trans (Nat.pow_le_pow_left (cap U hU) _)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

theorem group_bound (hd : (2:ℝ)^10 ≤ D) (hn : (n:ℝ) = D^40)
    (dyad : (2:ℝ)^b ≤ D^82) (bs : (b:ℝ)^2 ≤ D)
    (room : (n:ℝ)/2 ≤ ((n-u:ℕ):ℝ)) (hu : u ≤ b)
    (size : P.card ≤ n) (cap : ∀ U ∈ P, U.card ≤ b) :
    (∑ c ∈ groupCatalogue P u, charged b D c.2.card * (u.descFactorial c.2.card:ℝ) *
      (((n-u:ℕ):ℝ)⁻¹)^c.2.card) ≤ 1 := by
  have hD : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2^10).trans hd
  have dp : 0 < D := zero_lt_one.trans_le hD
  let f (j : ℕ) := charged b D j * (u.descFactorial j:ℝ) * (((n-u:ℕ):ℝ)⁻¹)^j
  change (∑ c ∈ groupCatalogue P u, f c.2.card) ≤ _
  rw [← sum_fiberwise_of_maps_to (t:=Ico 2 u) (g:=fun c : Block n × Block n => c.2.card)
    (by rintro ⟨U,S⟩ h; exact mem_Ico.mpr (mem_groupCatalogue.mp h).2.2)]
  refine le_trans (sum_le_sum (g:=fun _ => 1/D) fun j hj => ?_) ?_
  · rw [sum_congr rfl (g:=fun _ => f j) (fun c hc => congrArg f (mem_filter.mp hc).2),
      sum_const,nsmul_eq_mul]
    have card := Nat.cast_le (α:=ℝ) |>.mpr (group_card P u b j size cap)
    rw [Nat.cast_mul,Nat.cast_pow] at card
    exact (mul_le_mul_of_nonneg_right card (show 0 ≤ f j by
        unfold f; positivity [charged_nn b hD j])).trans
      (charged_slots hd hn dyad bs room hu (mem_Ico.mp hj).1)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one_div,div_le_one dp]
  have le : b ≤ b^2 := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) b
  exact le_trans (by exact_mod_cast ((Nat.sub_le u 2).trans hu).trans le :
    ((u-2:ℕ):ℝ) ≤ (b:ℝ)^2) bs

end Witness

end Response.Zigzag.Replica.FibreRepair
