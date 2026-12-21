module

public import Response.Zigzag.Minimum
public import Response.Zigzag.Price
@[expose] public section
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {u b l : ℕ → ℕ} {p : ℝ}

def income (n b l : ℕ) : ℝ :=
  min (stopAt n b / (2:ℝ)) (l * min (price n b) 1 / 2 / (2:ℝ)^(b.choose 2))

theorem income_rate (h : Peak u b p) (hp : 1 ≤ p)
    (hl : OrderAt u (fun i => (l i:ℝ)/(u i).choose (b i)) 0) :
    OrderAt u (fun i => income (u i) (b i) (l i)) 1 := by
  have hr := (price_rate h).minimum (OrderAt.fixed h.large zero_lt_one) h.large
  rw [min_eq_left (by linarith : 1-p ≤ 0)] at hr
  have ht := OrderAt.fixed h.large (show 0 < (2:ℝ) by norm_num)
  have hh := (((hl.mul hr).div ht).mul h.amount)
  rw [zero_add,sub_zero,sub_add_cancel] at hh
  have hx := (h.limit_size.div ht).minimum hh h.large
  rw [sub_zero,min_self] at hx
  apply hx.cong
  filter_upwards [h.lt] with i hi
  have hn := Nat.choose_pos hi.le
  unfold income expected
  congr 1
  field_simp

theorem income_low {n b l : ℕ} (hb : 2 ≤ b) :
    (2:ℝ)^(b.choose 2)*income n b l ≤ ((2:ℝ)^(b.choose 2)-1)*stopAt n b := by
  have hh : 2 ≤ (2:ℝ)^(b.choose 2) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.choose_pos hb : 1 ≤ b.choose 2)
  unfold income
  apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
  rw [← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem income_high {n b l : ℕ} :
    (2:ℝ)^(b.choose 2)*income n b l ≤ l*min (price n b) 1/2 := by
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact min_le_right _ _
end Response.Zigzag.Tilt
