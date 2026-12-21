module

public import RemovalTerminalLawEarlyTrackingBFLRoleUniformLedger
@[expose] public section

namespace JSP960.RemovalTerminalLaw

/-- Numerically discharge the finite correction in the true signed
ledger. L bounds all template edge counts, so L² bounds all pair
overlaps; the three small sources are the common local error, the
mass-step curvature, and the finite triangle deletion collision term. -/
theorem bflRole_ledger_error_envelope
    (L E C A B U P W V S ωζ rate K Q R : ℝ)
    (hER : E≤L) (hR : 0≤R)
    (hC : 0≤C) (hA : 0≤A) (hB : 0≤B) (hU : 0≤U) (hP : 0≤P)
    (hC' : C≤L^2) (hA' : A≤L^2) (hB' : B≤L^2) (hUP : U*P≤L^2)
    (hW' : W≤2*S) (hV' : V≤2*S) (hS : 0≤S)
    (hQ : 0<Q) (hrate : 0≤rate) (hK : 0≤K)
    (hloc : L*R/Q≤rate*(ωζ*S)/128)
    (hcurv : 2*L^2*(rate^2+rate*K/Q)+4*L^2/Q≤rate*ωζ/128) :
    E*R/Q+V*(C*rate^2+U*P*rate*K/Q)+(W*A+V*B)/Q≤rate*(ωζ*S)/64 := by
  have h1 : E*R/Q≤rate*(ωζ*S)/128 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hER hR) hQ.le).trans hloc
  have hC'' : C*rate^2≤L^2*rate^2 := mul_le_mul_of_nonneg_right hC' (sq_nonneg _)
  have hUP' : U*P*rate*K/Q≤L^2*rate*K/Q :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUP hrate) hK) hQ.le
  have h2a : C*rate^2+U*P*rate*K/Q≤L^2*(rate^2+rate*K/Q) := by
    calc
      _ ≤ L^2*rate^2+L^2*rate*K/Q := add_le_add hC'' hUP'
      _ = _ := by ring
  have hJ : 0≤C*rate^2+U*P*rate*K/Q := by positivity
  have h2 : V*(C*rate^2+U*P*rate*K/Q)≤2*S*(L^2*(rate^2+rate*K/Q)) :=
    mul_le_mul hV' h2a hJ (by positivity)
  have h3a : W*A+V*B≤4*S*L^2 := by
    calc
      _ ≤ 2*S*L^2+2*S*L^2 := add_le_add
        (mul_le_mul hW' hA' hA (by positivity))
        (mul_le_mul hV' hB' hB (by positivity))
      _ = _ := by ring
  have h3 := div_le_div_of_nonneg_right h3a hQ.le
  have h4 := mul_le_mul_of_nonneg_left hcurv hS
  calc
    _ ≤ rate*(ωζ*S)/128+2*S*(L^2*(rate^2+rate*K/Q))+4*S*L^2/Q := add_le_add (add_le_add h1 h2) h3
    _ = rate*(ωζ*S)/128+S*(2*L^2*(rate^2+rate*K/Q)+4*L^2/Q) := by ring
    _ ≤ rate*(ωζ*S)/128+S*(rate*ωζ/128) := add_le_add_right h4 _
    _ = _ := by ring

end JSP960.RemovalTerminalLaw
