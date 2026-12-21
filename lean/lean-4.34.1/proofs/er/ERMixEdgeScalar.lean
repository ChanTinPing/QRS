module

public import ERMixedPhi
@[expose] public section

/-! Two affine lower bounds on the entropy cost of an edge.
The linear corrections integrate to zero at fixed bare priors. -/
noncomputable section
namespace Response.ERLower.Mixed
open Real QRSColour

theorem mass_lb {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ entropyMass x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,entropyMass]; norm_num
  have e := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) hx
  rwa [mul_sub,mul_one,mul_inv_cancel₀ h.ne'] at e

theorem mass_div (x : ℝ) {y : ℝ} (hy : 0 < y) :
    y * entropyMass (x/y) = entropyMass x - x * log y := by
  by_cases h : x = 0
  · simp [h,entropyMass]
  rw [entropyMass,entropyMass,log_div h hy.ne',←mul_assoc,mul_div_cancel₀ _ hy.ne',mul_sub]

theorem gain_edge_lb {x y : ℝ} (hx : x ≤ 1) (hy : y ∈ Set.Ico (0:ℝ) 1) :
    gain x - gain y + (log (1-y) - 1/(1-y)) * (x-y) ≤
      entropyMass ((1-x)/(1-y)) := by
  have hp := sub_pos.mpr hy.2
  have m := mul_le_mul_of_nonneg_left (mass_lb (div_nonneg (sub_nonneg.mpr hx) hp.le)) hy.1
  have e := mass_div (1-x) hp
  unfold gain
  rw [show entropyMass (1-y) = (1-y) * log (1-y) from rfl]
  have f : y * ((1-x)/(1-y) - 1) = -(y/(1-y))*(x-y) := by field_simp; ring
  rw [f] at m
  have ee : 1/(1-y) * (x-y) = (x-y) + y/(1-y)*(x-y) := by field_simp; ring
  linarith only [e,m,ee]

theorem gain_edge_compl {x y u : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ≤ u) (hu : u < 1) :
    -log (1-y) - entropyMass ((1-x)/(1-y)) ≤
      (x - gain x) * (1/(1-u)) + (-log (1-y)/(1-y)) * (x-y) := by
  have hp := sub_pos.mpr (hy.trans_lt hu)
  have m : 0 ≤ x - gain x := sub_nonneg.mpr
    ((gain_bounds hx).2.1.trans (by nlinarith [hx.1,hx.2]))
  have e := mass_div (1-x) hp
  have f := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sub_pos.mpr hu)
    (sub_le_sub_left hy 1)) m
  refine le_trans ?_ (add_le_add_left f _)
  apply le_of_eq
  unfold gain
  field_simp
  linarith only [e]

#print axioms gain_edge_lb
#print axioms gain_edge_compl
end Response.ERLower.Mixed
