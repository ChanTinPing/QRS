module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedHigherActual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section

/-- Explicit enveloping polynomial for the physical second-jet Volterra system. -/
theorem degree_gate_physical_second_numbers {a h S X P : ℝ}
    (ha0 : 0≤a) (ha : a≤1) (hh : 1≤h) (hS : 0≤S) (hX : 0≤X)
    (hP : 1≤P) (hSP : S≤P) (hXP : X≤P) :
    let A := P/h
    let B := 100000*P^6
    let C := 200000*P^3*B
    let f := 2*(2*(12*A^2+(2*A+6*A)^2)+(6*(2*A+6*A))/h)
    let z := (2/h)*((8*A^2+(2*A+4*A)^2)+(2*(2*A+4*A)))
    let U := 2*X*S*(f+48*S*z)
    let F := 2*(2*(B/h^2)*a*2*(4*h)+2*(12*A*P+((2*A+6*A)*(2*(P*h)+6*P)+2*(2*A+6*A)*(4*h))))
    let Z := (2/h)*(8*A*P+(2*A+4*A)*(2*(P*h)+4*P)+2*(2*A+4*A)*(4*h))
    let V := 2*X*S*(F+48*S*Z)
    U≤B/h^2 ∧ 2*S*((4/h)*U+z)≤B/h^2 ∧ V≤C ∧ 2*S*((4/h)*V+Z)≤C/h := by
  intro A B C f z U F Z V
  have hp : 0<P := zero_lt_one.trans_le hP
  have h0 : 0<h := zero_lt_one.trans_le hh
  have hA0 : 0<A := by unfold A; positivity
  have hA : A≤P := div_le_self hp.le hh
  have hAA : A/h≤A^2 := by
    have hInvA : (1/h:ℝ)≤A := div_le_div_of_nonneg_right hP h0.le
    calc
      A/h=A*(1/h) := by ring
      _≤A*A := mul_le_mul_of_nonneg_left hInvA hA0.le
      _=_ := (pow_two A).symm
  have hAh : A*h=P := div_mul_cancel₀ _ h0.ne'
  have hInv : (1/h:ℝ)≤1 := (div_le_iff₀ h0).mpr (by simpa using hh)
  have hPpow (m n : ℕ) (hm : m≤n) : P^m≤P^n := pow_le_pow_right₀ hP hm
  have hS1 : 2*X*S≤2*P^2 := by
    simpa only [pow_two,mul_assoc] using
      (mul_le_mul_of_nonneg_left (mul_le_mul hXP hSP hS hp.le) (by norm_num : (0:ℝ)≤2))
  have hASq : A^2=P^2/h^2 := by unfold A; rw [div_pow]
  have hF0 : 0≤f := by dsimp [f]; positivity
  have hz0 : 0≤z := by dsimp [z]; positivity
  have hf : f≤400*A^2 := by
    have hl : (6*(2*A+6*A))/h=48*(A/h) := by ring
    dsimp only [f]
    rw [hl]
    nlinarith only [hAA]
  have hz : z≤112*A^2 := by
    have ht := mul_le_mul_of_nonneg_left hInv (show 0≤88*A^2 by positivity)
    have hEq : z=88*A^2*(1/h)+24*(A/h) := by dsimp [z]; ring
    rw [hEq]
    nlinarith only [ht,hAA]
  have hU : U≤12000*P^5/h^2 := by
    have hBnd : f+48*S*z≤(400+5376*P)*A^2 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hSP (by norm_num : (0:ℝ)≤48)) hz hz0 (by positivity)
      nlinarith only [hf,this]
    have hProd := mul_le_mul hS1 hBnd (by positivity : 0≤f+48*S*z) (by positivity : 0≤2*P^2)
    change 2*X*S*(f+48*S*z)≤_
    refine hProd.trans ?_
    rw [hASq,←mul_div_assoc,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    nlinarith only [hPpow 4 5 (by decide),pow_nonneg hp.le 5]
  have hU2 : 2*S*(4/h*U+z)≤100000*P^6/h^2 := by
    have hv : 4/h*U≤48000*P^5/h^2 := by
      have h4 : 4/h≤4 := by exact (div_le_iff₀ h0).mpr (by linarith)
      have Hu := mul_le_mul h4 hU (by dsimp [U]; positivity) (by norm_num)
      exact Hu.trans_eq (by ring)
    have hz' : z≤112*P^2/h^2 := by rw [hASq,←mul_div_assoc] at hz; exact hz
    have Hu := mul_le_mul (show 2*S≤2*P by linarith) (add_le_add hv hz')
      (by dsimp [U]; positivity : 0≤4/h*U+z) (by positivity : 0≤2*P)
    refine Hu.trans ?_
    rw [←add_div,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    nlinarith only [hPpow 3 6 (by decide),pow_nonneg hp.le 6]
  have hU' : U≤B/h^2 := hU.trans (div_le_div_of_nonneg_right
    (by dsimp [B]; nlinarith only [hPpow 5 6 (by decide),pow_nonneg hp.le 6]) (sq_nonneg h))
  have hP2B : P^2≤B := by dsimp [B]; nlinarith only [hPpow 2 6 (by decide),pow_nonneg hp.le 6]
  have hP3B : P^3≤B := by dsimp [B]; nlinarith only [hPpow 3 6 (by decide),pow_nonneg hp.le 6]
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hAP : A*P≤P^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hA hp.le
  have hAha : (B/h^2)*a*h≤B := by
    calc
      _=(B/h)*a := by field_simp; ring
      _≤B*1 := mul_le_mul (div_le_self hB0 hh) ha ha0 hB0
      _=_ := mul_one _
  have hF : F≤600*B := by
    have he : F=32*((B/h^2)*a*h)+48*(A*P)+64*(A*h*P)+192*(A*P)+256*(A*h) := by dsimp [F]; ring
    rw [he,hAh]
    nlinarith only [hAha,hAP,hP2B,hPpow 1 2 (by decide),hB0]
  have hZ : Z≤184*P^2/h := by
    have he : Z=(2/h)*(32*(A*P)+12*(A*h*P)+48*(A*h)) := by dsimp [Z]; ring
    rw [he,hAh]
    apply (le_div_iff₀ h0).mpr
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ h0.ne']
    nlinarith only [hAP,hPpow 1 2 (by decide),sq_nonneg P]
  have hZZ : Z≤184*P^2 := hZ.trans (div_le_self (by positivity) hh)
  have hV : V≤20000*P^2*B := by
    have hVal : F+48*S*Z≤600*B+8832*P^3 := by
      have h := mul_le_mul (show 48*S≤48*P by linarith) hZZ (by dsimp [Z]; positivity) (by positivity)
      nlinarith only [hF,h]
    have H := mul_le_mul hS1 hVal (by dsimp [F,Z]; positivity) (by positivity : 0≤2*P^2)
    have H' := mul_le_mul_of_nonneg_left hP3B (show 0≤8832*(2*P^2) by positivity)
    change 2*X*S*(F+48*S*Z)≤_
    nlinarith only [H,H',mul_nonneg (sq_nonneg P) hB0]
  have hVV : V≤C := by
    refine hV.trans ?_
    dsimp only [C]
    have H := mul_le_mul_of_nonneg_right (hPpow 2 3 (by decide)) hB0
    nlinarith only [H,mul_nonneg (pow_nonneg hp.le 3) hB0]
  have hV3 : 2*S*((4/h)*V+Z)≤C/h := by
    have hv : (4/h)*V≤(80000*P^2*B)/h := by
      exact (mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by ring)
    have H := mul_le_mul (show 2*S≤2*P by linarith) (add_le_add hv hZ)
      (by dsimp [V,F,Z]; positivity) (by positivity : 0≤2*P)
    refine H.trans ?_
    rw [←add_div,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h0.le
    dsimp only [C]
    have H' := mul_le_mul_of_nonneg_left hP2B (show 0≤P by positivity)
    have hB1 : 1≤B := by
      dsimp [B]
      nlinarith only [one_le_pow₀ hP (n:=6)]
    nlinarith only [mul_le_mul_of_nonneg_left hB1 (pow_nonneg hp.le 3),pow_nonneg hp.le 3]
  exact ⟨hU',hU2,hVV,hV3⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
