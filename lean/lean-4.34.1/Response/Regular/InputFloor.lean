module

public import Response.Regular.RawHellinger
public import Response.Regular.ShortMark
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

/-- A one-sided comparison of a mass with its reference. -/
theorem root_floor {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    (1-t)*y - (√x-√y)^2/t ≤ x := by
  rw [sub_le_comm,le_div_iff₀ ht]
  nlinarith only [sq_nonneg (t*√y + (√x-√y)),
    mul_nonneg ht.le (sq_nonneg (√x-√y)),sq_sqrt hx,sq_sqrt hy,
    congrArg (fun u => t*u) (sq_sqrt hx),congrArg (fun u => t*u) (sq_sqrt hy),
    congrArg (fun u => t^2*u) (sq_sqrt hy)]

theorem root_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ 2*y + 2*(√x-√y)^2 := by
  nlinarith only [sq_sqrt hx,sq_sqrt hy,sq_nonneg (√x-2*√y)]

theorem input_mass_floor {x y k e : ℝ} (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (floor : (1-1/10000000)/k ≤ y)
    (small : e ≤ (1/10^20)/k) (d : (√x-√y)^2 ≤ 64*e) :
    (1-1/1000000)/k ≤ x := by
  have r := root_floor hx hy (by norm_num : (0:ℝ) < 1/10000000)
  have h := mul_le_mul_of_nonneg_right floor hk.le
  have l := mul_le_mul_of_nonneg_right small hk.le
  rw [div_mul_cancel₀ _ hk.ne'] at h l
  rw [div_le_iff₀ hk]
  linarith only [h,l,mul_le_mul_of_nonneg_right d hk.le,mul_le_mul_of_nonneg_right r hk.le]

theorem input_cell_cap {x y k e : ℝ} (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (cap : y ≤ (1/10^10)/k)
    (small : e ≤ (1/10^20)/k) (d : (√x-√y)^2 ≤ 64*e) :
    x ≤ (1/10^9)/k := by
  rw [le_div_iff₀ hk] at small cap ⊢
  linarith only [small,cap,mul_le_mul_of_nonneg_right d hk.le,
    mul_le_mul_of_nonneg_right (root_upper hx hy) hk.le]

end Response.Regular
