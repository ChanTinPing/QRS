module

public import Response.SAT.GRealPrice
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
variable {t x p q B l : ℝ}

theorem ratio_low (ht : 0 ≤ t) (hu : t ≤ 1) :
    t^3 + (1-t^2)^2*1.9 ≤ 1 + 1.073*(1-t)*0.9 := by
  have hh : 0 ≤ 0.0657 - 0.9*t + 2.9*t^2 + 1.9*t^3 := by
    nlinarith only [sq_nonneg (t-0.134),mul_nonneg (sq_nonneg (t-0.134)) ht,
      sq_nonneg (t-0.14)]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hh]

theorem endpoint_low (ht : 0 ≤ t) (hu : t ≤ 1) (hq : 1 ≤ q) (hp : p ≤ 1.9) :
    t^3*q + (1-t^2)^2*p ≤ q + 1.073*(1-t)*max (p-q) 0 := by
  have h₁ : t^3 + (1-t^2)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sq_nonneg t)
      (show 0 ≤ 2-t-t^2 by nlinarith only [ht,hu,mul_nonneg ht (sub_nonneg.mpr hu)])]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ q by linarith)
  rcases le_total p q with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [h₂,mul_le_mul_of_nonneg_left h (sq_nonneg ((1:ℝ)-t^2))]
  rw [max_eq_left (sub_nonneg.mpr h)]
  have he := mul_le_mul_of_nonneg_right (ratio_low ht hu) (sub_nonneg.mpr h)
  have he' := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1.9*q-p by linarith)
  linarith only [he,he']

theorem bracket (hB : B ∈ Green.unit) (hl : l ∈ Set.Icc B 1)
    (hq : 1 ≤ q) (hp : p ∈ Set.Icc (1:ℝ) 1.9) :
    √l ^ 3*q + √(1-l) ^ 3*√(1-B)*p ≤
      q + 1.073*(1-√B)*max (p-q) 0 := by
  have hb := hB.1
  have ha := hl.1
  have hm := hl.2
  have hx := sqrt_nonneg l
  have ht := sqrt_nonneg B
  have hu := sqrt_le_one.mpr hB.2
  have hv := sqrt_le_one.mpr hm
  have hz := sqrt_le_sqrt ha
  have hd := sq_sqrt hb
  have he := sq_sqrt (hb.trans ha)
  have hg := sq_sqrt (sub_nonneg.mpr hm)
  have hi := sq_sqrt (sub_nonneg.mpr hB.2)
  have h₀ : √(1-l)^3 * √(1-B) ≤ (1-l)*(1-B) := by
    have hh := mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (sub_le_sub_left ha 1)) (sqrt_nonneg (1-B))
    rw [pow_succ,hg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.trans_eq ((sq _).symm.trans hi)) (sub_nonneg.mpr hm)
  have h₁ : (1-B)*(√l^3-1) ≤ (1-l)*(√B^3-1) := by
    have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
      (mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ √B+√l+√B*√l by positivity))
    nth_rw 1 [← hd]
    nth_rw 2 [← he]
    linarith only [hh]
  have h₂ := endpoint_low ht hu hq hp.2
  rw [hd] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ p by linarith [hp.1])
  rcases hB.2.eq_or_lt with h|h
  · have hh := ha.antisymm (by linarith)
    rw [← hh,h]
    norm_num
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  have ht' := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ q by linarith)
  have hr := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hm)
  have hs := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hB.2)
  linarith only [ht',hr,hs,mul_nonneg (sub_nonneg.mpr ha)
    (mul_nonneg (sub_nonneg.mpr hu) (le_max_right (p-q) (0:ℝ)))]
end Response.SAT.Frame