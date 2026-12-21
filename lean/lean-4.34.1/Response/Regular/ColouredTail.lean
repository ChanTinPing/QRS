module

public import Response.Regular.ColouredBudget
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Coloured

variable {W A V Ω : Type} [DecidableEq W] [Fintype W] [Fintype V] {t : Finset Ω}
    {r : Ω → W → W} {c : W → A} (D : Coloured c univ t r) (src : W → V)

include D in
theorem loop_mean {d γ : ℝ} (hd : 0 ≤ d) (hg : 0 < γ) (L : ℕ)
    (deg : ∀ v, ((sockets src univ v).card:ℝ) ≤ d)
    (f : floor c univ (2*(Fintype.card W*γ)))
    (large : 2*((2*L:ℕ):ℝ) < Fintype.card W * γ) :
    (∑ ω ∈ t, ((loops src (r ω) L).card:ℝ)) ≤ branches d (2*L)/γ*t.card := by
  let M := (Fintype.card W:ℝ)*γ
  have hp : 0 < M := lt_of_le_of_lt (by positivity) large
  have g : floor c univ (M + 2*((2*L:ℕ):ℝ)) := fun j hj =>
    le_trans (by unfold M; linarith only [large]) (f j hj)
  have e := sum_le_sum (s:=univ) fun i hi => D.reach_bound src hd hp.le (2*L) deg g hi (src i)
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ] at e
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (le_of_eq ?_) (e.trans_eq (by unfold M; field_simp))
  simp only [loops,reaches,card_filter,Nat.cast_sum]
  rw [sum_comm]

include D in
theorem marked_tail {d γ : ℝ} (hd : 0 ≤ d) (hg : 0 < γ) (L : ℕ)
    (deg : ∀ v, ((sockets src univ v).card:ℝ) ≤ d)
    (f : floor c univ (2*(Fintype.card W*γ)))
    (large : 2*((2*L:ℕ):ℝ) < Fintype.card W * γ) {s : ℝ} (hs : 0 < s) :
    (((t.filter fun ω => s < ((marked src (r ω) L).card:ℝ)).card:ℝ)) ≤
      (2*(branches d (2*L)/γ)/s)*t.card := by
  have h := D.loop_mean src hd hg L deg f large
  rw [div_mul_eq_mul_div,le_div_iff₀ hs,← nsmul_eq_mul,← sum_const,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [mul_sum]
  refine le_trans (sum_le_sum fun ω hw => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  refine (mem_filter.mp hw).2.le.trans ?_
  unfold marked
  rw [two_mul,← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))

end Response.Regular.Coloured
