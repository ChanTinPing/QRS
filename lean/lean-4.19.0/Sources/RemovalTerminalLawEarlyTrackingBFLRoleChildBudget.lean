module

public import RemovalTerminalLawEarlyTrackingBFLRoleUniformLedger
@[expose] public section

namespace JSP960.RemovalTerminalLaw

/-- The normalized child strip pays a third of the actual parent barrier,
after allowing all three physical ratios to fluctuate slightly. This
covers the ordinary child by taking V=W and S₀=S. -/
theorem bflRole_child_signed_budget
    (X W V S S₀ ζ κ q ω ωc σ : ℝ)
    (hW₀ : 0≤W) (hV : 0<V) (hS : 0≤S) (hζ : 0≤ζ) (hκ : 0≤κ)
    (hq : 0≤q) (hωc : 0≤ωc) (hσ : |σ|=1)
    (hWeight : 3*ωc=ω)
    (hW : W≤(257/256:ℝ)*S) (hVRel : S₀≤(257/256:ℝ)*V)
    (hqRel : q≤(257/256:ℝ)*κ) (hX : |X|≤ωc*ζ*q*S₀) :
    -(1+(1/64:ℝ))*κ*(ω*ζ*S)/3≤σ*((W/V)*X) := by
  let C : ℝ := 257/256
  have hC : 0≤C := by norm_num [C]
  have hRatio : (W/V)*S₀≤W*C := by
    calc
      _ ≤ (W/V)*(C*V) := mul_le_mul_of_nonneg_left hVRel (div_nonneg hW₀ hV.le)
      _ = _ := by field_simp [hV.ne']
  have hA : |(W/V)*X|≤W*C*(ωc*ζ*q) := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hW₀ hV.le)]
    calc
      _ ≤ (W/V)*(ωc*ζ*q*S₀) := mul_le_mul_of_nonneg_left hX (div_nonneg hW₀ hV.le)
      _ = ((W/V)*S₀)*(ωc*ζ*q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRatio (by positivity)
  have hB : W*C*(ωc*ζ*q)≤(C*C*C)*(κ*(ωc*ζ*S)) := by
    calc
      _ ≤ C*S*C*(ωc*ζ*q) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hC) (by positivity)
      _ ≤ C*S*C*(ωc*ζ*(C*κ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hqRel (mul_nonneg hωc hζ)) (by positivity)
      _ = _ := by ring
  have hC' : C*C*C≤1+(1/64:ℝ) := by norm_num [C]
  have hD := hA.trans (hB.trans (mul_le_mul_of_nonneg_right hC' (by positivity)))
  have h := neg_abs_le (σ*((W/V)*X))
  rw [abs_mul,hσ,one_mul] at h
  rw [←hWeight]
  nlinarith only [hD,h]

theorem bflRole_same_variable_feedback_favorable (W V X σ K : ℝ)
    (hW : 0≤W) (hV : 0<V) (hX : 0≤σ*X) (hK : 0≤K) :
    -K≤σ*((W/V)*X) := by
  rw [show σ*((W/V)*X)=(W/V)*(σ*X) by ring]
  exact (neg_nonpos.mpr hK).trans (mul_nonneg (div_nonneg hW hV.le) hX)

end JSP960.RemovalTerminalLaw
