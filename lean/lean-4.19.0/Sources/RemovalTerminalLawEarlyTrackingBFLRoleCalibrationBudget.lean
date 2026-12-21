module

public import RemovalTerminalLawEarlyTrackingBFLRoleCodegreeCorridor
@[expose] public section

namespace JSP960.RemovalTerminalLaw

theorem bflRole_triangle_and_row_calibration (D κ ζ A C : ℝ)
    (hD : 0<D) (hζ : 0<ζ) (hA : 0≤A) (hA' : A≤1) (hC : 0≤C)
    (hSmall : 2*A*ζ≤1/512)
    (hQ : |κ-D|≤2*A*ζ*D) :
    D≤(257/256:ℝ)*κ ∧ D/2≤κ ∧ |κ-D|≤4*A*(κ*ζ) ∧
      ∀ x : ℝ,|x-D|≤C*ζ*D → |x-κ|≤(2*C+4)*(κ*ζ) := by
  have H := (abs_le.mp hQ).1
  have H' := mul_le_mul_of_nonneg_right hSmall hD.le
  have hL : (511/512:ℝ)*D≤κ := by linarith only [H,H']
  have hH : D≤(257/256:ℝ)*κ := by nlinarith only [hL,hD]
  have hh : D/2≤κ := by linarith only [hL,hD]
  have h2 : D≤2*κ := by linarith only [hh]
  have hK : |κ-D|≤4*A*(κ*ζ) := by
    have h := mul_le_mul_of_nonneg_left h2 (show 0≤2*A*ζ by positivity)
    nlinarith only [hQ,h]
  refine ⟨hH,hh,hK,?_⟩
  intro x hx
  have hX := abs_add_le (x-D) (D-κ)
  rw [sub_add_sub_cancel,abs_sub_comm D κ] at hX
  have hY := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hζ.le)
  have hκ : 0≤κ := by linarith only [hh,hD]
  have hAY := mul_le_mul_of_nonneg_right hA' (show 0≤4*(κ*ζ) by positivity)
  nlinarith only [hX,hx,hK,hY,hAY]

end JSP960.RemovalTerminalLaw
