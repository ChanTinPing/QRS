module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TrueFourCycleNativeInitialPaidOnlyCorrection
public import TrueFourCycleNativeDoubleFactorial
public import TrueFourCycleNativeFreshRowEnvelope
@[expose] public section

/-! The same clock factorial pays three length inventories:
named shape, actual old stopped births and the ordinary abstract
suffix. A bounded number of missing payments only contributes
a fixed power of the handoff row density, not another label sum. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival Set
open scoped BigOperators
noncomputable section

theorem late_three_part_factorial_series
    {R x y z : ℝ} (hR : 1≤R) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (E A B C : ℕ) :
    (∑ a∈Finset.range A,∑ b∈Finset.range B,∑ c∈Finset.range C,
      (R+(a:ℝ)+(b:ℝ)+(c:ℝ))^E*x^a*y^b*z^c/((a+b+c).factorial:ℝ))≤
      (R^E*(E.factorial:ℝ)*Real.exp 1)^3*Real.exp (Real.exp 1*(x+y+z)) := by
  let X (a : ℕ) := (R+(a:ℝ))^E*x^a/(a.factorial:ℝ)
  let Y (b : ℕ) := (R+(b:ℝ))^E*y^b/(b.factorial:ℝ)
  let Z (c : ℕ) := (R+(c:ℝ))^E*z^c/(c.factorial:ℝ)
  have hR0 : 0≤R := by linarith
  have hP (a b c : ℕ) : R+(a:ℝ)+(b:ℝ)+(c:ℝ)≤(R+(a:ℝ))*(R+(b:ℝ))*(R+(c:ℝ)) := by
    have h₁ : R+(a:ℝ)+(b:ℝ)≤(R+(a:ℝ))*(R+(b:ℝ)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show (0:ℝ)≤a by positivity),
        mul_nonneg (sub_nonneg.mpr hR) (show (0:ℝ)≤b by positivity),
        mul_nonneg (show (0:ℝ)≤a by positivity) (show (0:ℝ)≤b by positivity),
        mul_nonneg (sub_nonneg.mpr hR) (show 0≤R by positivity)]
    have h₂ : R+(a:ℝ)+(b:ℝ)+(c:ℝ)≤(R+(a:ℝ)+(b:ℝ))*(R+(c:ℝ)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0≤R+(a:ℝ)+(b:ℝ) by positivity),
        mul_nonneg (show (0:ℝ)≤c by positivity) (show (0:ℝ)≤(a:ℝ)+(b:ℝ)+(R-1) by linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b])]
    exact h₂.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hF (a b c : ℕ) : (a.factorial:ℝ)*(b.factorial:ℝ)*(c.factorial:ℝ)≤((a+b+c).factorial:ℝ) := by
    have h₁ := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
    have h₂ := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (a+b) c)
    exact_mod_cast (Nat.mul_le_mul_right (c.factorial) h₁).trans h₂
  have hCompare (a b c : ℕ) :
      (R+(a:ℝ)+(b:ℝ)+(c:ℝ))^E*x^a*y^b*z^c/((a+b+c).factorial:ℝ)≤X a*Y b*Z c := by
    let s := (R+(a:ℝ))*(R+(b:ℝ))*(R+(c:ℝ))
    have hNum : (R+(a:ℝ)+(b:ℝ)+(c:ℝ))^E*x^a*y^b*z^c≤s^E*x^a*y^b*z^c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (hP a b c) _) (by positivity)) (by positivity)) (by positivity)
    calc
      _ ≤ s^E*x^a*y^b*z^c/((a+b+c).factorial:ℝ) := div_le_div_of_nonneg_right hNum (by positivity)
      _ ≤ s^E*x^a*y^b*z^c/((a.factorial:ℝ)*(b.factorial:ℝ)*(c.factorial:ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hF a b c)
      _ = X a*Y b*Z c := by simp [s,X,Y,Z,mul_pow]; ring
  have hSum (f : ℕ→ℝ) :
      (∑ a∈Finset.range A,∑ b∈Finset.range B,∑ c∈Finset.range C, f a*Y b*Z c)=
        (∑ a∈Finset.range A,f a)*(∑ b∈Finset.range B,Y b)*(∑ c∈Finset.range C,Z c) := by
    calc
      _ = ∑ a∈Finset.range A,∑ b∈Finset.range B, f a*Y b*(∑ c∈Finset.range C,Z c) := by
        simp only [Finset.mul_sum]
      _ = ∑ a∈Finset.range A, f a*(∑ b∈Finset.range B,Y b)*(∑ c∈Finset.range C,Z c) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [←Finset.sum_mul,←Finset.mul_sum]
      _ = _ := by rw [←Finset.sum_mul,←Finset.sum_mul]
  calc
    _ ≤ ∑ a∈Finset.range A,∑ b∈Finset.range B,∑ c∈Finset.range C,X a*Y b*Z c :=
      Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>Finset.sum_le_sum (fun c _=>hCompare a b c)))
    _ = _ := hSum X
    _ ≤ ((R^E*(E.factorial:ℝ)*Real.exp 1)*Real.exp (Real.exp 1*x))*
      ((R^E*(E.factorial:ℝ)*Real.exp 1)*Real.exp (Real.exp 1*y))*
      ((R^E*(E.factorial:ℝ)*Real.exp 1)*Real.exp (Real.exp 1*z)) := by
      exact mul_le_mul (mul_le_mul (polynomial_exponential_envelope hR hx E A)
        (polynomial_exponential_envelope hR hy E B) (Finset.sum_nonneg (fun b _=>by positivity))
        (by positivity)) (polynomial_exponential_envelope hR hz E C)
        (Finset.sum_nonneg (fun c _=>by positivity)) (by positivity)
    _ = _ := by rw [mul_add,mul_add,Real.exp_add,Real.exp_add]; ring

theorem late_actual_mixed_bounded_missing_payments
    {N p D C R : ℝ} (hN : 0≤N) (hp : 0≤p) (hD : 1024≤D)
    (hC : 0≤C) (hR : 1≤R) (hLive : N*p^2≤2*D) (A B K E ℓ : ℕ)
    (paid : ℕ→ℕ→ℕ→ℕ)
    (hPaid : ∀ a b k,paid a b k≤a+b+k ∧ a+b+k-paid a b k≤ℓ) :
    let α := paidWindowMass D 1
    (∑ a∈Finset.range A,∑ b∈Finset.range B,∑ k∈Finset.range K,
      (R+(a:ℝ)+(b:ℝ)+(k:ℝ))^E*C^(a+b+k)*
      N^(a+b)*p^(5+2*(a+b))*(3*D)^k*
      (α^(paid a b k)/((paid a b k).factorial:ℝ))) ≤
      p^5*(2*D)^ℓ*(R^(E+ℓ)*((E+ℓ).factorial:ℝ)*Real.exp 1)^3*
        Real.exp ((7/2)*Real.exp 1*C*Real.log (1+2*D)) := by
  intro α
  have hD0 : 0<D := by linarith
  have hBox : (1:ℝ)∈Icc 0 1 := by norm_num
  have hA : 0<α := by
    unfold α paidWindowMass
    exact div_pos (Real.log_pos (by linarith)) (by positivity)
  have hA1 : α≤1 := (paid_window_small_on_unit hD hBox).2.trans (by norm_num)
  have hLo : 1/(2*D)≤α := by
    unfold α paidWindowMass
    simp only [mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity : 0≤2*D)
    calc
      (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hInv : 1/α≤2*D := (div_le_iff₀ hA).mpr
    (by simpa [mul_comm] using (div_le_iff₀ (show 0<2*D by positivity)).mp hLo)
  let x := C*(2*D)*α
  let y := C*(2*D)*α
  let z := C*(3*D)*α
  have hS := late_three_part_factorial_series hR (show 0≤x by positivity)
    (show 0≤y by positivity) (show 0≤z by positivity) (E+ℓ) A B K
  have hComp (a b k : ℕ) :
      (R+(a:ℝ)+(b:ℝ)+(k:ℝ))^E*C^(a+b+k)*N^(a+b)*p^(5+2*(a+b))*
        (3*D)^k*(α^(paid a b k)/((paid a b k).factorial:ℝ))≤
      (p^5*(2*D)^ℓ)*((R+(a:ℝ)+(b:ℝ)+(k:ℝ))^(E+ℓ)*x^a*y^b*z^k/((a+b+k).factorial:ℝ)) := by
    let m := a+b+k
    let u := R+(a:ℝ)+(b:ℝ)+(k:ℝ)
    have hu : 0≤u := by unfold u; positivity
    have hDel := remove_unpaid_mark_slots_factorial_cost m (paid a b k) ℓ
      (hPaid a b k).1 (hPaid a b k).2 hA hA1
    have hS' : (↑(m+1):ℝ)/α≤u*(2*D) := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul _ hInv (by positivity) hu
      unfold m u
      push_cast
      linarith
    have hNormalized : α^(paid a b k)/((paid a b k).factorial:ℝ)≤
        (u*(2*D))^ℓ*(α^m/(m.factorial:ℝ)) :=
      hDel.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS' _) (by positivity))
    have hLabels : N^(a+b)*p^(5+2*(a+b))≤p^5*(2*D)^(a+b) := by
      calc
        _ = p^5*(N*p^2)^(a+b) := by rw [pow_add p 5,pow_mul,mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hLive _) (by positivity)
    calc
      _ ≤ u^E*C^m*(p^5*(2*D)^(a+b))*(3*D)^k*((u*(2*D))^ℓ*(α^m/(m.factorial:ℝ))) := by
        rw [mul_assoc (u^E*C^m) (N^(a+b)) (p^(5+2*(a+b)))]
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLabels (show 0≤u^E*C^m by positivity)) (by positivity))
          hNormalized (by positivity) (by positivity)
      _ = _ := by
        unfold m x y z
        rw [pow_add C,pow_add C,pow_add α,pow_add α,pow_add (2*D),pow_add, mul_pow]
        simp only [mul_pow]
        unfold u
        ring
  have hSum := Finset.sum_le_sum (s:=Finset.range A) (fun a _=>
    Finset.sum_le_sum (s:=Finset.range B) (fun b _=>Finset.sum_le_sum (s:=Finset.range K) (fun k _=>hComp a b k)))
  simp only [←Finset.mul_sum] at hSum
  refine hSum.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_)
  have hForm : x+y+z=(7/2)*C*Real.log (1+2*D) := by
    unfold x y z α paidWindowMass
    field_simp [hD0.ne']
    ring
  rw [hForm,show Real.exp 1 * (7 / 2 * C * Real.log (1 + 2 * D)) =
    (7 / 2) * Real.exp 1 * C * Real.log (1 + 2 * D) by ring,mul_assoc (p^5*(2*D)^ℓ)]

end
end JSP960.TrueFourCycle
