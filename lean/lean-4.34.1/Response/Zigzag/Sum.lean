module

public import Response.Zigzag.Power
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag.OrderAt
variable {u : ℕ → ℕ} {x y : ℕ → ℝ} {a b : ℝ}

theorem add (hx : OrderAt u x a) (hy : OrderAt u y b)
    (hu : Tendsto u atTop atTop) :
    OrderAt u (fun i => x i + y i) (max a b) := by
  have h := hx.rate.max hy.rate
  have hh := h.add (fixed hu (by norm_num : (0:ℝ) < 2)).rate
  rw [add_zero] at hh
  have he := hx.pos.and (hy.pos.and ((large_log.comp hu).eventually (eventually_gt_atTop 0)))
  refine ⟨?_,tendsto_of_tendsto_of_tendsto_of_le_of_le' h hh ?_ ?_⟩
  · filter_upwards [he] with i hi using add_pos hi.1 hi.2.1
  · filter_upwards [he] with i hi
    obtain ⟨hp,hq,hr⟩ := hi
    exact max_le (div_le_div_of_nonneg_right (log_le_log hp (by linarith)) hr.le)
      (div_le_div_of_nonneg_right (log_le_log hq (by linarith)) hr.le)
  filter_upwards [he] with i hi
  obtain ⟨hp,hq,hr⟩ := hi
  change 0 < log (u i) at hr
  change log (x i + y i) / log (u i) ≤ max _ _ + log 2 / log (u i)
  rcases le_total (x i) (y i) with hl|hl
  · apply le_trans _ (add_le_add_left (le_max_right _ _) _)
    rw [← add_div,← log_mul hq.ne' (by norm_num)]
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) hr.le
  apply le_trans _ (add_le_add_left (le_max_left _ _) _)
  rw [← add_div,← log_mul hp.ne' (by norm_num)]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) hr.le

theorem times (hu : Tendsto u atTop atTop) {t : ℝ} (ht : 0 < t)
    (hx : Tendsto x atTop (𝓝 t)) : OrderAt u x 0 :=
  ⟨hx.eventually (lt_mem_nhds ht),(hx.log ht.ne').div_atTop (large_log.comp hu)⟩

theorem nat (hx : OrderAt u x a) (m : ℕ) : OrderAt u (fun i => x i ^ m) (m*a) := by
  simpa only [Real.rpow_natCast] using hx.power m
end Response.Zigzag.OrderAt
