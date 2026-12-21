module

public import Response.Zigzag.End
public import Response.Zigzag.Row
@[expose] public section
open Real Filter Finset
open scoped Topology
noncomputable section
namespace Response.Zigzag.Peak
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)
include h

theorem sharp_ratio : OrderAt u (fun i => Sharp.ratio (u i) (b i)) (-(4/5)) := by
  have hh := ((h.small.nat 2).mul (h.dyadic.power (1/10))).div h.denominator
  norm_num at hh
  apply hh.cong
  filter_upwards with i
  rw [Sharp.ratio,← Real.rpow_natCast (2:ℝ) (b i),← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf

theorem sharp_tail : OrderAt u (fun i => Sharp.tail (u i) (b i)) (-(1/5)) := by
  have he := (h.dyadic.power (3/5)).div (OrderAt.fixed h.large
    (show 0 < (2:ℝ)^((1:ℝ)/2) by positivity))
  have ht := (h.small.mul (OrderAt.base h.large)).div he
  norm_num at ht
  apply ht.cong
  filter_upwards with i
  rw [Sharp.tail,Real.rpow_sub (by norm_num : (0:ℝ)<2),
    show 3*(b i:ℝ)/5 = (b i:ℝ)*(3/5) by ring,
    Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]

theorem sharp_pairs (ha : a ≤ 3/2) : ∀ᶠ i in atTop,
    (∑ s : Label (u i) (b i), ∑ t, overlap s t) ≤
    ((u i).choose (b i):ℝ) * (2 * (2:ℝ)^((b i).choose 2)) := by
  have ht := h.small.mul (h.sharp_tail.add (h.amount.mul (h.sharp_ratio.nat 2)) h.large)
  have ho := OrderAt.fixed h.large zero_lt_one
  filter_upwards [h.lt,h.sharp_ratio.smaller ho h.large (by norm_num),
    h.sharp_tail.smaller ho h.large (by norm_num),
    ht.smaller ho h.large (by push_cast; rw [zero_add,max_lt_iff]; constructor <;> linarith)]
      with i hi hr hs hp
  apply (Sharp.cross hi.le hr.le hs.le).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := mul_le_mul_of_nonneg_right hp.le
    (by positivity : 0 ≤ (2:ℝ)^((b i).choose 2))
  unfold expected at hm
  rw [mul_assoc,add_mul,mul_right_comm (_ / _),div_mul_cancel₀ _ (by positivity)] at hm
  unfold Sharp.bill
  linarith
end Response.Zigzag.Peak
