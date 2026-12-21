module

public import Response.Regular.CappedGauge
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {x y A B ε : ℝ}

/-- The correction paid for raising the opposite entry on a capped
soft pair is linear in the inverse cap and in the Hellinger energy. -/
theorem capped_correction (c : CapReady x y A B) (he : 0 ≤ ε) (small : y ≤ ε*B) :
    |capped x y A B - y| ≤ √y*|√x-√y| + 2*ε*(√x-√y)^2 := by
  have hx := c.input
  have hy := c.reference
  have a := c.left
  have b := c.right
  have n : 0 ≤ 2*ε*(√x-√y)^2 := by positivity
  have w : √y*|√x-√y| = |√x*√y - y| := by
    rw [show √x*√y-y = √y*(√x-√y) by nlinarith [sq_sqrt hy],
      abs_mul,abs_of_nonneg (sqrt_nonneg y)]
  rw [w]
  by_cases l : 4*y < √x*√y
  · have u := cap_large_ratio hx hy l
    have m : x ≤ 2*(√x-√y)^2 := by nlinarith [u.2,sq_sqrt hx,sq_sqrt hy]
    have v : x*y/B ≤ 2*ε*(√x-√y)^2 := by
      rcases (show 0 ≤ B by linarith).eq_or_lt with z | p
      · rw [← z,div_zero]; exact n
      · refine le_trans (b:=x*ε) ((div_le_iff₀ p).mpr ?_) ?_
        · linarith only [mul_le_mul_of_nonneg_left small hx]
        · linarith only [mul_le_mul_of_nonneg_left m he]
    rw [abs_of_nonneg (by linarith : 0 ≤ √x*√y-y)]
    have lo : y ≤ capped x y A B := le_max_of_le_left (le_min (by linarith) (by linarith))
    rw [abs_of_nonneg (sub_nonneg.mpr lo)]
    exact sub_le_iff_le_add.mpr (max_le ((min_le_left _ _).trans (by linarith)) (by linarith))
  · rw [capped_unchanged hx hy ((not_lt.mp l).trans a) ((not_lt.mp l).trans b)]
    exact le_add_of_nonneg_right n

theorem capped_conditional {r s J P : ℝ} (hr : 0 < r) (hs : 0 < s)
    (c : CapReady x (J*(r*s)) (r*P) (s*P)) :
    let U := capped x (J*(r*s)) (r*P) (s*P) / r
    let V := capped x (J*(r*s)) (s*P) (r*P) / s
    0 ≤ U ∧ U ≤ P ∧ 0 ≤ V ∧ V ≤ P ∧ U*V = J*x := by
  intro U V
  have hy := c.reference
  have a : 0 ≤ r*P := by linarith [c.left]
  have b : 0 ≤ s*P := by linarith [c.right]
  obtain ⟨u,v⟩ := capped_range c.input hy a b c.product
  obtain ⟨p,q⟩ := capped_range c.input hy b a c.swap.product
  refine ⟨div_nonneg u hr.le,(div_le_iff₀ hr).mpr (v.trans_eq (mul_comm _ _)),
    div_nonneg p hs.le,(div_le_iff₀ hs).mpr (q.trans_eq (mul_comm _ _)),?_⟩
  unfold U V
  rw [div_mul_div_comm,capped_product c.input hy a b c.product,div_eq_iff (mul_pos hr hs).ne']
  ring

end Response.Regular
