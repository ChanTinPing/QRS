module

public import Response.Zigzag.Bracket
public import Response.Zigzag.Side
@[expose] public section
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b : ℕ} {K : ℝ}
def project (n b : ℕ) (a : ℝ) :=
  min ((n:ℝ)/(b-5)) (max a ((n:ℝ)/(b-2)))

theorem bracket (hn : 0 < n) (hb : 50 ≤ b) (a : ℝ) : Bracket n b (project n b a) := by
  have h : (50:ℝ) ≤ b := by exact_mod_cast hb
  have h5 : 0 < (b:ℝ)-5 := by linarith
  have h2 : 0 < (b:ℝ)-2 := by linarith
  unfold project
  constructor
  · exact hb
  · exact lt_min (by positivity) ((show (0:ℝ)<n/(b-2) by positivity).trans_le (le_max_right _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ h5).mp (min_le_left _ _)
  rw [mul_comm]
  exact (div_le_iff₀ h2).mp (le_min (div_le_div_of_nonneg_left (by positivity)
    h5 (by linarith)) (le_max_right _ _))

theorem closer (h : Bracket n b K) (a : ℝ) : |project n b a-K| ≤ |a-K| := by
  have hb : (50:ℝ) ≤ b := by exact_mod_cast h.size
  have hl : K ≤ (n:ℝ)/(b-5) := (le_div_iff₀ (by linarith : 0 < (b:ℝ)-5)).mpr (by rw [mul_comm]; exact h.low)
  have hu : (n:ℝ)/(b-2) ≤ K := (div_le_iff₀ (by linarith : 0 < (b:ℝ)-2)).mpr (by rw [mul_comm]; exact h.high)
  unfold project
  rcases le_total a K with hx|hx
  · rw [min_eq_right ((max_le hx hu).trans hl),abs_of_nonpos (sub_nonpos.mpr (max_le hx hu)),
      abs_of_nonpos (sub_nonpos.mpr hx)]
    linarith [le_max_left a ((n:ℝ)/(b-2))]
  rw [max_eq_left (hu.trans hx),abs_of_nonneg (sub_nonneg.mpr (le_min hl hx)),
    abs_of_nonneg (sub_nonneg.mpr hx)]
  linarith [min_le_right ((n:ℝ)/(b-5)) a]

theorem sizes {u b : ℕ → ℕ} (h : Peak u b) :
    ∀ᶠ i in atTop, 0 < u i ∧ 50 ≤ b i ∧ 4*b i ≤ u i := by
  filter_upwards [h.large.eventually (eventually_gt_atTop 0), h.big.eventually
    (eventually_ge_atTop 50),h.little.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
      with i hn hb hi
  have ht : 0 < (u i:ℝ) := by positivity
  rw [div_lt_iff₀ ht] at hi
  exact ⟨hn,by exact_mod_cast hb,by exact_mod_cast (show 4*(b i:ℝ) ≤ u i by linarith)⟩
end Response.Zigzag.Tilt
