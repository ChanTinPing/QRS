module

public import BookPrivateCavityBFLForwardScaling
public import BookPrivateCavityBFLForwardPinUpper
@[expose] public section

namespace JSP960.BookPrivateCavity

/-- At the BFL density, a typical endpoint gate has D=Np² members
inside a true link of size m=Np. Its normalized spectral fluctuation
must beat sqrt(D)/m=1/sqrt(N); the cutoff does not relax this test. -/
theorem bfl_spectral_gate_threshold {N p : ℝ} (hN : 0 < N) (hp : 0 < p) :
    Real.sqrt (N*p^2)/(N*p) = (Real.sqrt N)⁻¹ := by
  rw [Real.sqrt_mul hN.le,Real.sqrt_sq hp.le]
  have hh := Real.sq_sqrt hN.le
  field_simp [hN.ne',hp.ne',Real.sqrt_ne_zero'.mpr hN]
  nlinarith

/-- The shortest legs of BFL fans are too short to make the present
trace-root estimate sufficient by exponent arithmetic alone. -/
theorem bfl_trace_root_short_leg_deficit {M T : ℕ} (hM : 0 < M) (hT : 1 < T)
    {a : ℝ} (ha : a ≤ 1/(M:ℝ)) {r : ℕ} (hr : r ≤ M) :
    (a/(2*(T:ℝ)))*(r:ℝ) < 1/2 := by
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  have hTp : (1:ℝ)<T := by exact_mod_cast hT
  have hR : (r:ℝ) ≤ M := by exact_mod_cast hr
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg _
  have h1 : a*(r:ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ha hr0).trans ?_
    calc
      _ ≤ (1/(M:ℝ))*(M:ℝ) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 1 := by field_simp [hMp.ne']
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [h1,hTp])

/-- A true centered-link estimate at its random-like scale D^{-1/2}
would have enough exponent above half the fan width. -/
theorem bfl_square_root_link_noise_exponent (M r : ℕ) (hM : 0 < M)
    (hr : (M:ℝ)/2 < r) : (r:ℝ)/(M:ℝ) > 1/2 := by
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  exact (lt_div_iff₀ hMp).mpr (by linarith)

end JSP960.BookPrivateCavity

