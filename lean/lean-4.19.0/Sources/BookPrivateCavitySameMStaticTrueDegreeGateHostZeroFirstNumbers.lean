module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroFirstActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section

theorem degree_gate_zero_first_moving_numbers {h X S P ζ : ℝ}
    (hh : 1≤h) (hX : 1≤X) (hS : 0≤S) (hSX : S≤X) (hXP : X≤P)
    (hζ : 1/h≤ζ) :
    let D := 2200*X^3*ζ
    let δ := 8*X/h
    let M := P/h
    let J := S*((2*(2*M+4*M)+D)/h)
    let R := 2*S*(ζ+4/h)
    let ε := 3*D/h+2*(D*(2*M+6*M)+6*M*δ+3*J)+R/h
    X*S*ε≤60000*P^6*ζ/h ∧ J≤2212*P^4*ζ/h := by
  intro D δ M J R ε
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hx0 : 0<X := zero_lt_one.trans_le hX
  have hp0 : 0<P := hx0.trans_le hXP
  have hp : 1≤P := hX.trans hXP
  have hz : 0≤ζ := (one_div_pos.mpr hh0).le.trans hζ
  have hPpow (i j : ℕ) (hij : i≤j) : P^i≤P^j := pow_le_pow_right₀ hp hij
  have hP3 : P≤P^3 := by simpa using hPpow 1 3 (by decide)
  have hDc : D≤2200*P^3*ζ := by unfold D; gcongr
  have hR : R≤10*P*ζ := by
    have h1 : ζ+4/h≤5*ζ := by
      have H := mul_le_mul_of_nonneg_left hζ (show 0≤(4:ℝ) by norm_num)
      simp only [one_div,one_mul] at H
      rw [div_eq_mul_inv (4:ℝ)]
      linarith only [H]
    dsimp only [R]
    exact (mul_le_mul (show 2*S≤2*P by linarith [hSX.trans hXP]) h1 (by positivity) (by positivity)).trans_eq (by ring)
  have hJ : J≤2212*P^4*ζ/h := by
    have hm : M≤P*ζ := by dsimp [M]; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hζ hp0.le
    have H : 2*(2*M+4*M)+D≤2212*P^3*ζ := by
      nlinarith only [hm,hDc,mul_le_mul_of_nonneg_right hP3 hz]
    unfold J
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul (hSX.trans hXP) H (by positivity) hp0.le).trans_eq (by ring)) hh0.le
  have hD1 : 3*D/h≤6600*P^4*ζ/h := by
    apply div_le_div_of_nonneg_right _ hh0.le
    nlinarith only [hDc,mul_le_mul_of_nonneg_right (hPpow 3 4 (by decide)) hz]
  have hD2 : D*(2*M+6*M)≤17600*P^4*ζ/h := by
    have H := mul_le_mul_of_nonneg_right hDc (show 0≤2*M+6*M by unfold M; positivity)
    exact H.trans_eq (by dsimp [M]; ring)
  have hY : 6*M*δ≤48*P^4*ζ/h := by
    have H := mul_le_mul_of_nonneg_left hζ (show 0≤48*P*X/h by positivity)
    have H' : P*X≤P^4 := by
      have H := mul_le_mul_of_nonneg_left hXP hp0.le
      exact (H.trans_eq (pow_two P).symm).trans (hPpow 2 4 (by decide))
    calc
      _=(48*P*X/h)*(1/h) := by dsimp [M,δ]; ring
      _≤(48*P*X/h)*ζ := H
      _≤_ := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (show 48*P*X≤48*P^4 by nlinarith only [H']) hh0.le) hz).trans_eq (by ring)
  have hR1 : R/h≤10*P^4*ζ/h := by
    apply div_le_div_of_nonneg_right _ hh0.le
    nlinarith only [hR,mul_le_mul_of_nonneg_right (show P≤P^4 by simpa using hPpow 1 4 (by decide)) hz]
  have hE : ε≤60000*P^4*ζ/h := by
    unfold ε
    have H := add_le_add (add_le_add hD1 (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hD2 hY) (mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ)≤3)))
      (by norm_num : (0:ℝ)≤2))) hR1
    refine H.trans ?_
    have hQ : 0≤P^4*ζ/h := by positivity
    calc
      _=55178*(P^4*ζ/h) := by ring
      _≤60000*(P^4*ζ/h) := mul_le_mul_of_nonneg_right (by norm_num) hQ
      _=_ := by ring
  have hE0 : 0≤ε := by dsimp [ε,D,δ,M,J,R]; positivity
  have hXs : X*S≤P^2 := by rw [pow_two]; exact mul_le_mul hXP (hSX.trans hXP) hS hp0.le
  exact ⟨(mul_le_mul hXs hE hE0 (sq_nonneg P)).trans_eq (by ring),hJ⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
