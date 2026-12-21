module

public import Response.ER.Determinant
@[expose] public section
open Real
noncomputable section
namespace Response.ER.Reverse
variable {x t y z v : ℝ} {k : ℕ}
theorem det_change (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |det k x t y z - det k x t v z| ≤ 80 * |x-t| * |y-v| := by
  have he : inv k x v * (det k x t y z - det k x t v z) =
      inv k x z * det k x t y v + (inv k x y - inv k x v) * det k x t v z := by
    unfold det; ring
  have hp := (bound hk hx hv).1
  have hh := congrArg abs he
  rw [abs_mul, abs_of_pos (by linarith : 0 < inv k x v)] at hh
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hp)
  rw [hh]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  have hu : |v-z| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hz.2],by linarith [hv.2,hz.1]⟩
  have hq := (det_le hk hx ht hv hz).trans (mul_le_of_le_one_right (by positivity) hu)
  have h1 := mul_le_mul (norm hk hx hz) (det_le hk hx ht hy hv) (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul (inv_diff hk hx hy hv) hq (abs_nonneg _) (by positivity)
  linarith

theorem weighted {w : ℝ → ℝ} (hw : ∀ a ∈ Set.Icc (0:ℝ) 1, |w a| ≤ 1)
    (hl : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |w a-w b| ≤ |a-b|)
    (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |w y * det k x t y z - w v * det k x t v z| ≤ 88 * |x-t| * |y-v| := by
  rw [show w y * det k x t y z - w v * det k x t v z =
    w y * (det k x t y z - det k x t v z) + (w y-w v) * det k x t v z by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  have hu : |v-z| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hz.2],by linarith [hv.2,hz.1]⟩
  have hq := (det_le hk hx ht hv hz).trans (mul_le_of_le_one_right (by positivity) hu)
  have h1 := (mul_le_of_le_one_left (abs_nonneg _) (hw y hy)).trans (det_change hk hx ht hy hz hv)
  have h2 := mul_le_mul (hl _ hy _ hv) hq (abs_nonneg _) (by positivity)
  linarith
end Response.ER.Reverse
