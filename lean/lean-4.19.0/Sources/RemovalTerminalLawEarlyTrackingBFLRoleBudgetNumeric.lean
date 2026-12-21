module

public import RemovalTerminalLawEarlyTrackingBFLRoleLedgerEnvelope
@[expose] public section

namespace JSP960.RemovalTerminalLaw

theorem bflRole_local_error_small
    (L κ ζ S W r η ηS ηO ω C : ℝ)
    (hL : 0<L) (hκ : 0≤κ) (hζ : 0≤ζ) (hS : 0≤S)
    (hW : W≤2*S) (hr : 0≤r) (hηO : 0≤ηO) (hω : 0≤ω) (hC : 0≤C)
    (hE₁ : r*η≤κ*ζ/(16384*L))
    (hE₂ : r*ηS≤κ*ζ/(16384*L))
    (hE₃ : r*(4*ηO+ω)≤κ*ζ/(16384*L))
    (hE₄ : C≤κ*ζ/(16384*L)) :
    let R := κ*ζ*S/(128*L)
    20*r*η*S+C*W≤R ∧ 2*r*ηS*S+C*W≤R ∧ W*r*(4*ηO+ω)≤R := by
  let P := κ*ζ/(16384*L)
  have hP : 0≤P := by unfold P; positivity
  have h1 := mul_le_mul_of_nonneg_right hE₁ (show 0≤20*S by positivity)
  have h2 := mul_le_mul_of_nonneg_right hE₂ (show 0≤2*S by positivity)
  have h3 := mul_le_mul_of_nonneg_right hE₃ (show 0≤2*S by positivity)
  have h4 := mul_le_mul_of_nonneg_right hE₄ (show 0≤2*S by positivity)
  have h5 := mul_le_mul_of_nonneg_left hW hC
  have h6 := mul_le_mul_of_nonneg_right hW
    (mul_nonneg hr (show 0≤4*ηO+ω by positivity))
  change r*η*(20*S)≤P*(20*S) at h1
  change r*ηS*(2*S)≤P*(2*S) at h2
  change r*(4*ηO+ω)*(2*S)≤P*(2*S) at h3
  change C*(2*S)≤P*(2*S) at h4
  have A : κ*ζ*S/(128*L)=128*(P*S) := by unfold P; field_simp [hL.ne']; ring
  dsimp only
  rw [A]
  have hPS := mul_nonneg hP hS
  exact ⟨by nlinarith only [h1,h4,h5,hPS],by nlinarith only [h2,h4,h5,hPS],
    by nlinarith only [h3,h6,hPS]⟩

theorem bflRole_curvature_error_small
    (L rate K Q ζ κ ω : ℝ)
    (hL : 0<L) (hx : 0<rate) (hQ : 0<Q) (hζ : 0<ζ) (hω : 1≤ω)
    (hκ : rate*Q=κ) (hK : K≤2*κ)
    (hSmall : rate/ζ≤1/(8192*L^2))
    (hSmall' : 1/(κ*ζ)≤1/(8192*L^2)) :
    2*L^2*(rate^2+rate*K/Q)+4*L^2/Q≤rate*(ω*ζ)/128 := by
  have hRate : rate≤ζ/(8192*L^2) := by
    have H := (div_le_iff₀ hζ).mp hSmall
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H
  have hInv : 1/κ≤ζ/(8192*L^2) := by
    rw [←div_div] at hSmall'
    have H := (div_le_iff₀ hζ).mp hSmall'
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H
  have hK' : rate*K/Q≤2*rate^2 := by
    apply (div_le_iff₀ hQ).mpr
    rw [←hκ] at hK
    nlinarith only [mul_le_mul_of_nonneg_left hK hx.le]
  have hH := mul_le_mul_of_nonneg_left (add_le_add_right hK' (rate^2)) (show 0≤2*L^2 by positivity)
  have hR := mul_le_mul_of_nonneg_left hRate (show 0≤6*L^2*rate by positivity)
  have hI := mul_le_mul_of_nonneg_left hInv (show 0≤4*L^2*rate by positivity)
  have hEq : 4*L^2*rate*(1/κ)=4*L^2/Q := by rw [←hκ]; field_simp
  have hR' : 6*L^2*rate*(ζ/(8192*L^2))=6*rate*ζ/8192 := by field_simp [hL.ne']
  have hI' : 4*L^2*rate*(ζ/(8192*L^2))=4*rate*ζ/8192 := by field_simp [hL.ne']
  rw [hR'] at hR
  rw [hI',hEq] at hI
  have hZ : 0≤rate*ζ := mul_nonneg hx.le hζ.le
  have hW := mul_le_mul_of_nonneg_right hω hZ
  nlinarith only [hH,hR,hI,hZ,hW]

end JSP960.RemovalTerminalLaw
