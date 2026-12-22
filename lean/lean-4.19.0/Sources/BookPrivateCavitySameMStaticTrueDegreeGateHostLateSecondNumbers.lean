module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSecondMainSharp
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem degree_gate_late_second_numbers (h s K ζ : ℝ) (hh : 0<h) (hs : 0≤s) (hsK : s≤K)
    (hK : 1≤K) (hζ : 1/h≤ζ) :
    let m := K/h
    let R := 2*h
    let η := K*ζ
    let E := 100*K^9*ζ
    let Elog := 42*K^5*ζ
    (2*((4*Elog+4*m)+(2*R*(3*(m*η))+4*s*(ζ+1/h))+(6*m*η)*(2*R))+
      (E+E+2*E)+(2*(2*m)+6*m)*(6*K)≤1000*K^9*ζ) ∧
    (1000*K^9*ζ+(K*ζ)*(2*(8*m)*(2*R)+(8*m)*(8*K*h)+2*K)+
      2*(6*(K/h)+12*(8*m)*K)≤1400*K^9*ζ) ∧
    (K*s*(2*(1400*K^9*ζ)+(4*s+4*s^2)*ζ+4*s^2*ζ)≤3000*K^11*ζ) := by
  intro m R η E Elog
  have hk : 0≤K := zero_le_one.trans hK
  have hz : 0≤ζ := (one_div_pos.mpr hh).le.trans hζ
  have hp (j : ℕ) (hj : j≤9) : K^j*ζ≤K^9*ζ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hj) hz
  have h1 : K*ζ≤K^9*ζ := by simpa using hp 1 (by decide)
  have hKinv : K/h≤K*ζ := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hζ hk
  have hK2inv : K^2/h≤K^2*ζ := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hζ (sq_nonneg K)
  have hsInv : s*(ζ+1/h)≤2*K*ζ := by
    have H := add_le_add_right hζ ζ
    exact (mul_le_mul hsK H (by positivity) hk).trans_eq (by ring)
  refine ⟨?_,?_,?_⟩
  · calc
      _=336*K^5*ζ+8*(K/h)+72*K^2*ζ+8*(s*(ζ+1/h))+400*K^9*ζ+60*(K^2/h) := by
        dsimp [m,R,η,E,Elog]; field_simp; ring
      _≤_ := by nlinarith only [hKinv,hK2inv,hsInv,h1,hp 2 (by decide),hp 5 (by decide),mul_nonneg (pow_nonneg hk 9) hz]
  · calc
      _=1000*K^9*ζ+66*K^2*ζ+64*K^3*ζ+12*(K/h)+192*(K^2/h) := by
        dsimp [m,R]; field_simp; ring
      _≤_ := by nlinarith only [hKinv,hK2inv,h1,hp 2 (by decide),hp 3 (by decide),mul_nonneg (pow_nonneg hk 9) hz]
  · have h2 : s^2*ζ≤K^9*ζ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsK 2) hz).trans (hp 2 (by decide))
    have h3 : s*ζ≤K^9*ζ := (mul_le_mul_of_nonneg_right hsK hz).trans h1
    have hF : 2*(1400*K^9*ζ)+(4*s+4*s^2)*ζ+4*s^2*ζ≤3000*K^9*ζ := by
      nlinarith only [h2,h3,mul_nonneg (pow_nonneg hk 9) hz]
    have hKs : K*s≤K^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hsK hk
    exact (mul_le_mul hKs hF (by positivity) (sq_nonneg K)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
