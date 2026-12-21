module

public import TrueFourCycleEffectiveSignedResourceProxyPathLogSquareTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set
open scoped Topology
noncomputable section

/-- The signed operator total-length tail is negligible even after
polynomial actual mask mass, dimensions, centre and horizon factors.
This is separate from the pre-rebase native factorial tail. -/
theorem effective_proxy_phase_tail_with_polynomial_host_factors
    (A P B : ℝ) (o : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ (K : ℕ) (X Y : ℝ),
      (Real.log (N:ℝ))^2+(o:ℝ)≤K →
      X≤(N:ℝ)^P → Y≤A*Real.log (N:ℝ) →
      X*(Real.exp Y/(2:ℝ)^(K-o+1))≤(N:ℝ)^(-B) := by
  filter_upwards [effective_proxy_log_square_phase_tail A (B+P),
    eventually_ge_atTop (1:ℕ)] with N hPhase hN K X Y hK hX hY
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hko : o≤K := by
    have H : (o:ℝ)≤(K:ℝ) := by nlinarith only [hK,sq_nonneg (Real.log (N:ℝ))]
    exact_mod_cast H
  have H : (Real.log (N:ℝ))^2≤(K-o+1:ℕ) := by
    rw [Nat.cast_add,Nat.cast_sub hko,Nat.cast_one]
    linarith only [hK]
  calc
    _ ≤ (N:ℝ)^P*(Real.exp Y/(2:ℝ)^(K-o+1)) :=
      mul_le_mul_of_nonneg_right hX (by positivity)
    _ ≤ (N:ℝ)^P*(Real.exp (A*Real.log (N:ℝ))/(2:ℝ)^(K-o+1)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hY) (by positivity))
        (by positivity)
    _ ≤ (N:ℝ)^P*(N:ℝ)^(-(B+P)) :=
      mul_le_mul_of_nonneg_left (hPhase _ H) (by positivity)
    _ = _ := by rw [←Real.rpow_add hN₀,show P+-(B+P) = -B by ring]

#print axioms effective_proxy_phase_tail_with_polynomial_host_factors
end
end JSP960.TrueFourCycle
