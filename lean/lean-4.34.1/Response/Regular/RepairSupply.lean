module

public import Response.Regular.RepairMove
public import Response.Regular.SelfVariance
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def touched (src : W → V) (R : W → W → Prop) (U : Finset W) (i j : W) :=
  if R i j then sockets src U (src j) else ∅

def penalty (src : W → V) (R : W → W → Prop) (U : Finset W) (i j : W) :=
  ((touched src R U i j).card:ℝ)

omit [Fintype V] [DecidableEq W] in
theorem penalty_le {w : W → ℝ} (pos : ∀ i, 1 ≤ w i) (i j : W) :
    penalty src R U i j ≤ Load src R U w i j := by
  unfold penalty touched Load
  split
  · have h := sum_le_sum (s:=sockets src U (src j)) fun a _ => pos a
    simpa using h
  · simp

omit [Fintype V] in
theorem supply {q : W → W} (turn : Function.Involutive q) (stays : ∀ a ∈ U, q a ∈ U)
    (sym : ∀ a b, R a b → R b a) :
    (U.card:ℝ) ≤ (reserve src R U q).card + 2 * score U (penalty src R U) q := by
  let S := U.biUnion fun i => touched src R U i (q i)
  have covers (j) (hj : j ∈ U) (h : j ∉ S) : quiet src R U q (src j) := by
    intro a ha e r
    have d : R (q a) (q (q a)) := by rw [turn]; exact sym _ _ r
    apply h
    refine mem_biUnion.mpr ⟨q a,stays a ha,?_⟩
    rw [touched,ite_eq_left d,turn]
    exact mem_filter.mpr ⟨hj,e.symm⟩
  have sub : U ⊆ reserve src R U q ∪ (S ∪ S.image q) := by
    intro a ha
    by_cases h : a ∈ S
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases e : q a ∈ S
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,e,turn a⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨ha,covers a ha h,covers _ (stays a ha) e⟩)
  have b : S.card ≤ ∑ i ∈ U, (touched src R U i (q i)).card := card_biUnion_le
  have e := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl ((card_union_le _ _).trans
      (Nat.add_le_add b (card_image_le.trans b)))))
  rw [two_mul]
  simp only [score,penalty,← Nat.cast_sum]
  exact_mod_cast e

end Response.Regular.Repair
