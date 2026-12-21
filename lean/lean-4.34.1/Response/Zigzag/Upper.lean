module

public import Response.Zigzag.Cheb
public import Response.Zigzag.Cost
public import Response.Zigzag.Phase
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag

theorem error_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)^((1:ℝ)/2+s))^2) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)^(2*s))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 2*s)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : 0 < (n:ℝ) := by positivity
  rw [← Real.rpow_mul_natCast h0.le,show (1/2+s)*(↑(2:ℕ):ℝ) = 1+2*s by push_cast; ring,
      Real.rpow_add h0,Real.rpow_one]
  field_simp

theorem sqrt_window {s : ℝ} (hs : 0 < s) : ∃ c : ℕ → ℝ, Tendsto (fun n =>
    prob n (fun x => |x - c n| ≤ (n:ℝ) ^ ((1:ℝ)/2+s))) atTop (𝓝 1) := by
  choose c hc using cost
  refine ⟨c,?_⟩
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (error_zero hs)
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact tail (hc n) (by positivity)
  exact Eventually.of_forall fun n => prob_le (n := n)
    (fun x => |x - c n| ≤ (n:ℝ) ^ ((1:ℝ)/2+s))

theorem endpoint_upper {t : ℝ} (ht : t = 0 ∨ t = 1) {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℕ → ℝ, Tendsto (fun i => prob (u i)
      (fun x => |x - c i| ≤ (u i:ℝ) ^ (zig t + s))) atTop (𝓝 1) := by
  have he : zig t = 1/2 := by rcases ht with rfl|rfl <;> norm_num [zig]
  rw [he]
  obtain ⟨c,hc⟩ := sqrt_window hs
  exact ⟨c ∘ u,hc.comp hu⟩
end Response.Zigzag
