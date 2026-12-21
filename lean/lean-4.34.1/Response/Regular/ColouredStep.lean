module

public import Response.Regular.ColouredPins
public import Response.Regular.ColouredRoute
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Coloured

variable {W A V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} {c : W → A} (D : Coloured c U t r) (src : W → V)

def reaches (U : Finset W) (t : Finset Ω) (r : Ω → W → W) (L : ℕ) (i : W) (v : V) :=
  t.filter fun ω => route src (r ω) U L i v

include D in
theorem pinned_step {i j : W} {L : ℕ} (v : V) :
    ((pinned (reaches src U t r (L+1) i v) r i j).card:ℝ) ≤
      (if src j = v then ((pinned t r i j).card:ℝ) else 0) +
      ∑ a ∈ sockets src (rest U i j) (src j),
        ((reaches src (rest U i j) (pinned t r i j) r L a v).card:ℝ) := by
  by_cases m : src j = v
  · rw [ite_eq_left m]
    exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (filter_subset _ _)))) (by positivity)
  rw [ite_eq_right m,zero_add]
  let S := sockets src (rest U i j) (src j)
  let f := fun a => reaches src (rest U i j) (pinned t r i j) r L a v
  have sub : pinned (reaches src U t r (L+1) i v) r i j ⊆ S.biUnion f := by
    intro ω hw
    obtain ⟨e,z⟩ := mem_filter.mp hw
    obtain ⟨a,b⟩ := mem_filter.mp e
    have d := next_step src (r ω) (D.turn ω a) b
    rw [z] at d
    obtain ⟨u,h,s⟩ := d.resolve_left m
    exact mem_biUnion.mpr ⟨u,h,mem_filter.mpr ⟨mem_filter.mpr ⟨a,z⟩,s⟩⟩
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

include D in
omit [Fintype V] in
theorem initial {i : W} (hi : i ∈ U) (v : V) {M : ℝ} (f : floor c U M) :
    (M-1) * (∑ j ∈ U.erase i, if src j = v then ((pinned t r i j).card:ℝ) else 0) ≤
      ((sockets src U v).card:ℝ)*t.card := by
  rw [← sum_filter,mul_sum]
  have z := sum_le_sum (s:=(U.erase i).filter fun j => src j = v) fun j hj =>
    D.uniform f hi (mem_filter.mp hj).1
  rw [sum_const,nsmul_eq_mul] at z
  exact z.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ (erase_subset _ _)))) (Nat.cast_nonneg _))

end Response.Regular.Coloured
