module

public import Response.Zigzag.End
@[expose] public section
open Real Filter Finset
open scoped Topology
noncomputable section
namespace Response.Zigzag

def normalized (n b : ℕ) : ℝ := (b+1:ℝ) * (1 / expected n b + ratio n b ^ 2)
theorem bill_eq {n b : ℕ} (hn : b ≤ n) :
    bill n b = (n.choose b:ℝ) * normalized n b := by
  have hp : 0 < (n.choose b:ℝ) := by exact_mod_cast Nat.choose_pos hn
  unfold bill normalized expected
  field_simp

namespace Peak
variable {u b : ℕ → ℕ} (h : Peak u b)
include h

theorem rate_ratio : OrderAt u (fun i => ratio (u i) (b i)) (-((1:ℝ)/2)) := by
  have hh := ((h.small.nat 2).mul (h.dyadic.power (1/4))).div h.denominator
  norm_num at hh
  apply hh.cong
  filter_upwards with i
  rw [ratio,← Real.rpow_natCast (2:ℝ) (b i),← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf

theorem rate : OrderAt u (fun i => normalized (u i) (b i)) (-1) := by
  have one := OrderAt.fixed h.large zero_lt_one
  have hh := (h.small.add one h.large).mul
    (((one.div h.amount).add (h.rate_ratio.nat 2) h.large))
  norm_num at hh
  simpa only [normalized,one_div] using hh

theorem close_price : ∀ᶠ i in atTop,
    (b i:ℝ) * (u i:ℝ) ≤ (2:ℝ)^(3*(b i:ℝ)/4 - 1/2) := by
  have he := (h.dyadic.power (3/4)).div (OrderAt.fixed h.large
    (show 0 < (2:ℝ)^((1:ℝ)/2) by positivity))
  have ht := (h.small.mul (OrderAt.base h.large)).smaller he h.large (by norm_num)
  filter_upwards [ht] with i hi
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),show 3*(b i:ℝ)/4 = (b i:ℝ)*(3/4) by ring,
    Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  exact hi.le

theorem pair_bound : ∀ᶠ i in atTop,
    (∑ s : Label (u i) (b i), ∑ t, overlap s t) ≤
    ((u i).choose (b i):ℝ)^2 * normalized (u i) (b i) := by
  filter_upwards [h.lt,h.close_price,
    h.rate_ratio.smaller (OrderAt.fixed h.large zero_lt_one) h.large (by norm_num)] with i hi hc hr
  apply (cross hi.le hr.le hc).trans_eq
  rw [bill_eq hi.le]
  ring
end Peak
end Response.Zigzag
