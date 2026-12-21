module

public import RemovalTerminalLawEarlyTrackingBFLRoleFeedback
public import RemovalTerminalLawEarlyTrackingBFLOuterBias
@[expose] public section

namespace JSP960.RemovalTerminalLaw

/-- Density normalized by the actual remaining edge mass, so the one-step
scale uses exactly 3/m, with no deterministic density offset. -/
theorem bflRole_scale_curvature (k : ℕ) (q x B H O Q : ℝ)
    (hq : 0≤q) (hx : 0≤x) (h₁ : x≤1) (hB : 0≤B)
    (hH : 0≤H) (hQ : 0<Q) :
    let q' := q*(1-x)^k
    |((q-q')-(k:ℝ)*x*q)*B+(q'-q)*H/Q+O/Q|≤
       q*(k.choose 2:ℝ)*x^2*B+q*k*x*H/Q+|O|/Q := by
  dsimp only
  let q' := q*(1-x)^k
  have h := binomial_decay_second k x hx h₁
  dsimp only at h
  have hEq : q-q'-(k:ℝ)*x*q = -q*((k:ℝ)*x-(1-(1-x)^k)) := by dsimp [q']; ring
  have hq' : q'≤q := by
    simpa only [mul_one,q'] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ (sub_nonneg.mpr h₁) (by linarith : 1-x≤1)) hq
  have h₂ : q-q'≤q*k*x := by
    have hh := mul_nonneg hq h.1
    dsimp [q'] at hh ⊢
    nlinarith only [hh]
  change |(q-q'-(k:ℝ)*x*q)*B+(q'-q)*H/Q+O/Q|≤_
  calc
    _ ≤ (|(q-q'-(k:ℝ)*x*q)*B|+|(q'-q)*H/Q|)+|O/Q| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      rw [hEq]
      simp only [abs_mul,abs_neg,abs_of_nonneg hq,abs_of_nonneg h.1,abs_of_nonneg hB,
        abs_div,abs_mul,abs_of_nonpos (sub_nonpos.mpr hq'),abs_of_nonneg hH,
        abs_div,abs_of_pos hQ,neg_sub]
      exact add_le_add (add_le_add
        (by simpa only [mul_assoc q _ _] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 hq) hB)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hH) hQ.le)) le_rfl

end JSP960.RemovalTerminalLaw
