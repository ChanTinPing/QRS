module

public import Response.Zigzag.Scale
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag

structure OrderAt (u : ℕ → ℕ) (x : ℕ → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ i in atTop, 0 < x i
  rate : Tendsto (fun i => log (x i) / log (u i)) atTop (𝓝 a)

namespace OrderAt
variable {u : ℕ → ℕ} {x y : ℕ → ℝ} {a b : ℝ}

theorem mul (hx : OrderAt u x a) (hy : OrderAt u y b) :
    OrderAt u (fun i => x i * y i) (a+b) := by
  refine ⟨?_,(hx.rate.add hy.rate).congr' ?_⟩
  · filter_upwards [hx.pos,hy.pos] with i hi hj using mul_pos hi hj
  filter_upwards [hx.pos,hy.pos] with i hi hj
  rw [log_mul hi.ne' hj.ne',add_div]

theorem div (hx : OrderAt u x a) (hy : OrderAt u y b) :
    OrderAt u (fun i => x i / y i) (a-b) := by
  refine ⟨?_,(hx.rate.sub hy.rate).congr' ?_⟩
  · filter_upwards [hx.pos,hy.pos] with i hi hj using div_pos hi hj
  filter_upwards [hx.pos,hy.pos] with i hi hj
  rw [log_div hi.ne' hj.ne',sub_div]

theorem power (hx : OrderAt u x a) (t : ℝ) :
    OrderAt u (fun i => x i ^ t) (t*a) := by
  refine ⟨?_,(hx.rate.const_mul t).congr' ?_⟩
  · filter_upwards [hx.pos] with i hi using rpow_pos_of_pos hi _
  filter_upwards [hx.pos] with i hi
  rw [log_rpow hi,mul_div_assoc]

theorem cong (hx : OrderAt u x a) (h : x =ᶠ[atTop] y) : OrderAt u y a := by
  refine ⟨?_,hx.rate.congr' ?_⟩
  · filter_upwards [hx.pos,h] with i hi he; rwa [← he]
  filter_upwards [h] with i he; rw [he]

theorem base (hu : Tendsto u atTop atTop) : OrderAt u (fun i => (u i:ℝ)) 1 := by
  refine ⟨?_,tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi using by positivity
  filter_upwards [(large_log.comp hu).eventually (eventually_gt_atTop 0)] with i hi
  exact (div_self hi.ne').symm

theorem fixed (hu : Tendsto u atTop atTop) (ha : 0 < a) :
    OrderAt u (fun _ => a) 0 :=
  ⟨Eventually.of_forall fun _ => ha,tendsto_const_nhds.div_atTop (large_log.comp hu)⟩

theorem smaller (hx : OrderAt u x a) (hy : OrderAt u y b)
    (hu : Tendsto u atTop atTop) (he : a < b) : ∀ᶠ i in atTop, x i < y i := by
  filter_upwards [hx.pos,hy.pos,(large_log.comp hu).eventually (eventually_gt_atTop 0),
    hx.rate.eventually_lt hy.rate he] with i hi hj hk h
  exact (log_lt_log_iff hi hj).mp ((div_lt_div_iff_of_pos_right hk).mp h)

theorem zero (hx : OrderAt u x a) (hu : Tendsto u atTop atTop) (he : a < 0) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => ?_,fun c hc => hx.smaller (fixed hu hc) hu he⟩
  exact hx.pos.mono fun _ hi => hc.trans hi
end OrderAt
end Response.Zigzag
