module

public import ZigzagTransSites
@[expose] public section

/-! The retained placement weight and the shared free pairs use disjoint
sets of edges. The combined charge is the conditional placement ratio. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

theorem hole_free_ratio (Z : Finset (Label n (c+1))) (E F : ER.Edges n) (V : Block n) :
    (2:ℝ)^(F ∩ sector Z V).card * 2^((E ∩ F) \ Zigzag.holes Z).card ≤
      2^F.card / 2^(F \ (E ∪ sector Z V)).card := by
  let A := F ∩ sector Z V
  let B := (E ∩ F) \ Zigzag.holes Z
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun e ha hb => ?_
    exact (mem_sdiff.mp hb).2 (mem_inter.mp (mem_inter.mp ha).2).1
  have sub : A ∪ B ⊆ F ∩ (E ∪ sector Z V) := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_union_right _ (mem_inter.mp h).2⟩
    obtain ⟨he,hf⟩ := mem_inter.mp (mem_sdiff.mp h).1
    exact mem_inter.mpr ⟨hf,mem_union_left _ he⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint dis] at h
  rw [le_div_iff₀ (by positivity),←pow_add,←pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have h' := card_sdiff_add_card_inter F (E ∪ sector Z V)
  change A.card + B.card + _ ≤ _
  omega

theorem site_price {Z : Finset (Label n (c+1))} (ht : 3*tolerance n ≤ 1/2)
    (hd : Discrepancy Z V Q) (hs : Supports Z V Q) :
    exp ((internal Q).card*Uniform.intensity n (c+1) + (n:ℝ)^(0.21:ℝ)) /
      keptMass Z V Q (sector Z V) * V.card.factorial ≤ 2*exp (2*(n:ℝ)^(0.21:ℝ)) := by
  let H := sector Z V
  let t := (n:ℝ)^(0.21:ℝ)
  have he : exp ((internal Q).card*Uniform.intensity n (c+1) + t) ≤
      exp (2*t)*exp (mean V Q H) := by
    rw [←exp_add]
    apply exp_le_exp.mpr
    unfold Discrepancy at hd
    unfold t H
    linarith only [hd]
  have low : totalMass V Q H ≤ 2 * keptMass Z V Q H := by
    have lo := (mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-3*tolerance n by linarith)
      (total_pos V Q H).le).trans hs
    linarith only [lo]
  rw [div_mul_eq_mul_div,div_le_iff₀ (hs.positive ht)]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  refine le_trans ?_ (le_of_eq (show exp (2*t)*(2*keptMass Z V Q H) =
    2*exp (2*t)*keptMass Z V Q H by ring))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (exp_pos _).le)
  unfold totalMass
  exact le_of_eq (by ring)

#print axioms site_price
end Transition

end Response.Zigzag.Replica.FibreRepair
