module

public import Response.Regular.SelfRegion
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

include D in
theorem branch_partition {i : W} (hi : i ∈ U) :
    (∑ ω ∈ t, ((branch src R U (r ω) i).card:ℝ)) =
    ∑ j ∈ U.erase i, if R i j then ∑ ω ∈ pinned t r i j,
      ((region src R (rest U i j) (r ω) (src j)).card:ℝ) else 0 := by
  have z (j) : (if R i j then ∑ ω ∈ pinned t r i j,
      ((region src R (rest U i j) (r ω) (src j)).card:ℝ) else 0) =
      ∑ ω ∈ t, if r ω i = j then ((branch src R U (r ω) i).card:ℝ) else 0 := by
    rw [← sum_filter]
    by_cases h : R i j
    · rw [ite_eq_left h]
      refine sum_congr rfl fun ω hw => ?_
      rw [branch,(mem_filter.mp hw).2,ite_eq_left h]
    rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun ω hw => ?_
    rw [branch,(mem_filter.mp hw).2,ite_eq_right h,card_empty,Nat.cast_zero]
  simp only [z]
  rw [sum_comm (s:=U.erase i)]
  refine sum_congr rfl fun ω hw => ?_
  simp [D.stays ω hw i hi,D.free ω hw i hi]

include D in
theorem region_mean {Q : Finset W} (sub : U ⊆ Q) {z : W → ℝ} (pos : ∀ i, 0 ≤ z i)
    (bound : ∀ i ∈ U, (∑ ω ∈ t, ((branch src R U (r ω) i).card:ℝ)) ≤ z i * t.card)
    (x : V) :
    (∑ ω ∈ t, ((region src R U (r ω) x).card:ℝ)) ≤
      (1 + ∑ i ∈ sockets src Q x, z i) * t.card := by
  have h := sum_le_sum (s:=t) (fun ω hw => size src R U (r ω) (D.turn ω hw) x)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm] at h
  rw [add_mul,one_mul,sum_mul]
  refine h.trans (add_le_add le_rfl ((sum_le_sum fun i hi => bound i (mem_filter.mp hi).1).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => mul_nonneg (pos i) (Nat.cast_nonneg _)))))
  exact filter_subset_filter _ sub

end Response.Regular.SelfClass
