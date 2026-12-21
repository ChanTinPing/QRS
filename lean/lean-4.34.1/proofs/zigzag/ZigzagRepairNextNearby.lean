module

public import ZigzagRepairNextDistance
@[expose] public section

/-! A deterministic geometric series over the competing matchings. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {I : Type} [Fintype I] {P Q T Y : Menu n}

theorem half_sum (N : ℕ) : (∑ j ∈ range N, (1/2:ℝ)^j) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]
  linarith only [show (0:ℝ) ≤ (1/2:ℝ)^N by positivity]

theorem diff_injective (P : Menu n) :
    Function.Injective (fun Q : Menu n => (P \ Q,Q \ P)) := by
  intro A B h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  change P \ A = P \ B at x
  change A \ P = B \ P at y
  ext u
  have hx := Finset.ext_iff.mp x u
  have hy := Finset.ext_iff.mp y u
  simp only [mem_sdiff] at hx hy
  tauto

theorem competitor_count (M : I → Menu n) (s : ∀ i, Match Y b (M i))
    (inj : Function.Injective M) (same : ∀ i j, (M i).card = (M j).card)
    (i : I) (j : ℕ) :
    (univ.filter (fun r => (M i \ M r).card = j)).card ≤ (Y.card^2)^j := by
  let A := Y.powersetCard j
  have h : (univ.filter (fun r => (M i \ M r).card = j)).card ≤ (A ×ˢ A).card := by
    refine card_le_card_of_injOn (fun r => (M i \ M r,M r \ M i)) ?_
      (((diff_injective (M i)).comp inj).injOn)
    intro r hr
    have e := (mem_filter.mp hr).2
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans (s i).sub,e⟩,
      mem_powersetCard.mpr ⟨sdiff_subset.trans (s r).sub,(diff_card (same r i)).trans e⟩⟩
  unfold A at h
  rw [card_product,card_powersetCard] at h
  refine h.trans ?_
  rw [sq,mul_pow]
  exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)

theorem Packing.row (s : Packing Y b) (M : I → Menu n) (m : ∀ i, Match Y b (M i))
    (inj : Function.Injective M) (same : ∀ i j, (M i).card = (M j).card)
    (u : (Y.card:ℝ)^2 * exp (-1.05*b) ≤ 1/2) (i : I) :
    ∑ j, exp (-2.1 * ((residue (M i) \ residue (M j)).card:ℝ)) ≤ 2 := by
  let F (j : I) := exp (-2.1 * ((residue (M i) \ residue (M j)).card:ℝ))
  let d (j : I) := (M i \ M j).card
  have e := sum_fiberwise_of_maps_to (s:=univ) (t:=range ((M i).card+1)) (g:=d)
    (fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_card sdiff_subset))) F
  change ∑ j, F j ≤ 2
  rw [←e]
  refine le_trans (sum_le_sum ?_) (half_sum _)
  intro k _
  have point (j : I) (h : j ∈ univ.filter (fun j => d j = k)) : F j ≤ exp (-1.05*b)^k := by
    have r := s.dist (m i) (m j) (same i j)
    rw [show (M i \ M j).card = k from (mem_filter.mp h).2] at r
    have q := Nat.cast_le (α:=ℝ) |>.mpr r
    push_cast at q
    unfold F
    rw [← exp_natCast_mul,exp_le_exp]
    linarith only [q]
  refine (sum_le_sum point).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have c := Nat.cast_le (α:=ℝ) |>.mpr (competitor_count M m inj same i k)
  rw [Nat.cast_pow,Nat.cast_pow] at c
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) u _

#print axioms Packing.row
end Distance

end Response.Zigzag.Replica.FibreRepair
