module

public import Response.ER.Endpoints
public import Response.ER.MixedRate
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

open Real Set Response.ER Response.Overlap
noncomputable section
namespace Response.ERLower

/-- The ordinary-colouring rate is within .51/k of the selected warning score
throughout the full fixed-k window. Only a rough margin is needed for mixed types. -/
theorem ordinary_score_gap {k : ℕ} {d : ℝ} (hk : 100000000 ≤ k)
    (hw : d ∈ Icc (left k) (right k)) :
    ordinary k d - 0.51 / (k : ℝ) ≤ score k d := by
  let x : ℝ := k
  have hbig : (100000000 : ℝ) ≤ x := by
    change (100000000 : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk
  have hx : 0 < x := by linarith
  have hxm : 0 < x-1 := by linarith
  have hk' : 10000 ≤ k := by omega
  have hk₂ : 2 ≤ k := by omega
  obtain ⟨hd,P,hs,_,he,_⟩ := score_attained hk' hw
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have hleft : (2*x-1) * log x - 2 ≤ d := hw.1
  have hright : d ≤ (2*x-1) * log x := hw.2
  have hs' : wild P ≤ 2 / (x-1) := hs
  have hds : d * wild P ≤ 5 * log x := by
    apply (mul_le_mul_of_nonneg_left hs' hd.le).trans
    rw [← mul_div_assoc,div_le_iff₀ hxm]
    nlinarith only [hright,mul_nonneg (show 0 ≤ x-3 by linarith) hL]
  have hsqrt : (10000 : ℝ) ≤ √x :=
    (Real.le_sqrt (by norm_num) hx.le).mpr (by nlinarith only [hbig])
  have hl : 1000 * log x ≤ x := by
    have hl := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
    rw [log_sqrt hx.le] at hl
    nlinarith only [hl,sq_sqrt hx.le,
      mul_nonneg (show 0 ≤ √x-2000 by linarith only [hsqrt]) (sqrt_nonneg x)]
  have hlog : (1 : ℝ) / 101 ≤ log (101/100) := by
    have hz := log_le_sub_one_of_pos (by norm_num : 0 < ((101:ℝ)/100)⁻¹)
    rw [log_inv] at hz
    norm_num at hz ⊢
    linarith
  have hb : 6 * log x + 2 ≤ x * log (101/100) := by
    have h₁ := mul_le_mul_of_nonneg_left hlog hx.le
    linarith only [hl,h₁,hbig]
  have hExp : exp (-d*(1-wild P)/x) ≤ (101/100)/x^2 := by
    calc
      _ ≤ exp (log (101/100) - (log x + log x)) := by
        apply exp_le_exp.mpr
        rw [div_le_iff₀ hx]
        nlinarith only [hds,hleft,hb]
      _ = _ := by rw [exp_sub,exp_add,exp_log hx,exp_log (by norm_num : (0:ℝ) < 101/100),sq]
  have ha : expectedMissing k d P ≤ (101/100)/x := by
    unfold expectedMissing
    change x * exp (-d*(1-wild P)/x) ≤ _
    refine (mul_le_mul_of_nonneg_left hExp hx.le).trans_eq ?_
    field_simp
  have ha₀ : 0 ≤ expectedMissing k d P := by unfold expectedMissing; positivity
  have hcost : expectedMissing k d P / 2 + (expectedMissing k d P)^2/2 ≤ 0.51/x := by
    calc
      _ ≤ ((101/100)/x)/2 + ((101/100)/x)^2/2 := by gcongr
      _ ≤ _ := by field_simp; nlinarith only [hbig]
  have hh := sharp_lower hk₂ hd.le P
  rw [he]
  unfold ordinary
  have hbase : ((k : ℝ)-1)/(k : ℝ) = 1-1/(k : ℝ) := by
    have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  rw [hbase]
  dsimp only at hh
  simp only [x] at hcost
  linarith only [hh,hcost]

/-- Allow .01/k of slack in the mixed ordinary count and .02/k in the
multiplicity/order losses. An isolated-soft mass .49/k still leaves .02/k
of warning-rate gap. -/
theorem mixed_warning_margin {k : ℕ} {d rate fibre error : ℝ}
    (hk : 100000000 ≤ k) (hw : d ∈ Icc (left k) (right k))
    (hr : rate ≤ 2 * ordinary k d - 0.39 / (k : ℝ))
    (hf : 0.49 / (k : ℝ) ≤ fibre)
    (he : error ≤ 0.02 / (k : ℝ)) :
    rate - 2 * log 2 * fibre + error ≤ 2 * score k d - 0.02 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hz : (0.69 : ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have hLog : (0.69 : ℝ) * (0.49 / (k : ℝ)) ≤ log 2 * fibre :=
    mul_le_mul hz hf (by positivity) (by linarith)
  have h := ordinary_score_gap hk hw
  have hslack : 0 ≤ (0.0062 : ℝ) / k := div_nonneg (by norm_num) hkpos.le
  simp only [div_eq_mul_inv] at hr he hLog h hslack ⊢
  linarith only [hr,he,hLog,h,hslack]

end Response.ERLower

#print axioms Response.ERLower.ordinary_score_gap
#print axioms Response.ERLower.mixed_warning_margin
