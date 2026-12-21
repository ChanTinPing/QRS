module

public import RemovalTerminalLawEarlyTrackingBFLRolePhysicalDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw

/-- Use the child scale and the actual parent count to pay out a genuine
role feedback term. The two errors remain distinct: child centered error
and physical mean-vs-baseline mismatch. -/
theorem bflRole_weighted_companion_budget
    (W B κ κ₀ A S B₀ e a b : ℝ)
    (hW₀ : 0≤W) (hB : 0<B)

    (hW : W≤a*S) (hK : |κ-κ₀|≤e*κ)
    (hBscale : κ₀*B₀≤b*κ*B)
    (hA : |A-κ₀*B|≤κ₀*B₀) :
    |(W/B)*(A-κ*B)|≤a*S*κ*(b+e) := by
  have hAB : |A-κ*B|≤κ₀*B₀+|κ-κ₀| *B := by
    rw [show A-κ*B=(A-κ₀*B)-(κ-κ₀)*B by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_mul,abs_of_pos hB]
      exact add_le_add hA le_rfl)
  have hC : |A-κ*B|≤(b+e)*κ*B := by
    linarith only [hAB,hBscale,mul_le_mul_of_nonneg_right hK hB.le]
  have hD := mul_le_mul_of_nonneg_left hC (div_nonneg hW₀ hB.le)
  have hRes : (W/B)*((b+e)*κ*B)=W*(κ*(b+e)) := by field_simp [hB.ne']
  rw [hRes] at hD
  have hNon : 0≤κ*(b+e) := by
    have h1 := (abs_nonneg _).trans hC
    by_contra! hn
    have h2 : 0< - (κ*(b+e))*B := mul_pos (neg_pos.mpr hn) hB
    nlinarith only [h1,h2]
  rw [abs_mul,abs_of_nonneg (div_nonneg hW₀ hB.le)]
  exact hD.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hW hNon)

/-- Exact decrease upper bound for the true moving barrier Sζ. Its power
is one less than the template edge count, due to ζ proportional to p^-1. -/
theorem bflRole_barrier_move (e : ℕ) (x w : ℝ) (hx : 0≤x) (hx' : x≤1)
    (hw : 0≤w) : w-w*(1-x)^e≤(e:ℝ)*x*w := by
  have H := (binomial_decay_second e x hx hx').1
  nlinarith only [mul_nonneg H hw]

end JSP960.RemovalTerminalLaw
