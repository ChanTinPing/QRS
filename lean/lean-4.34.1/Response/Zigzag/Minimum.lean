module

public import Response.Zigzag.End
@[expose] public section
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag
variable {u b : ℕ → ℕ} {x y : ℕ → ℝ} {a p : ℝ}

theorem OrderAt.minimum (hx : OrderAt u x a) (hy : OrderAt u y p)
    (hu : Tendsto u atTop atTop) : OrderAt u (fun i => min (x i) (y i)) (min a p) := by
  refine ⟨?_,(hx.rate.min hy.rate).congr' ?_⟩
  · filter_upwards [hx.pos,hy.pos] with i hi hj using lt_min hi hj
  filter_upwards [hx.pos,hy.pos,(large_log.comp hu).eventually (eventually_gt_atTop 0)]
    with i hi hj hk
  change 0 < log (u i) at hk
  rcases le_total (x i) (y i) with h|h
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right (log_le_log hi h) hk.le)]
  rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right (log_le_log hj h) hk.le)]

theorem OrderAt.round_down (hx : OrderAt u x a) (ha : 0 < a) (hu : Tendsto u atTop atTop) :
    OrderAt u (fun i => (⌊x i⌋₊:ℝ)) a := by
  have hl : Tendsto x atTop atTop := by
    refine tendsto_atTop.2 (fun c => ?_)
    filter_upwards [(OrderAt.fixed hu (show 0 < |c|+1 by positivity)).smaller hx hu ha]
      with i hi using (le_abs_self c).trans (by linarith)
  have hh := hx.mul (OrderAt.times hu zero_lt_one (tendsto_nat_floor_div_atTop.comp hl))
  rw [add_zero] at hh
  apply hh.cong
  filter_upwards [hx.pos] with i hi
  simp only [Function.comp_apply]
  field_simp

def stopAt (n b : ℕ) := ⌊(n:ℝ)/(b:ℝ)^2⌋₊

theorem Peak.limit_size (h : Peak u b p) :
    OrderAt u (fun i => (stopAt (u i) (b i):ℝ)) 1 := by
  have hh := (OrderAt.base h.large).div (h.small.nat 2)
  simp only [mul_zero,sub_zero] at hh
  exact hh.round_down zero_lt_one h.large
end Response.Zigzag
