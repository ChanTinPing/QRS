module

public import BookJointSurvivalCostPowers
public import BookJointSurvivalPowerRates
@[expose] public section

/-! This is the uniform normalization passed to CodegreeMomentAssembly.
It holds for any family of actual finite-rank positive-seed events as
soon as its stopped tracker supplies the explicit finite ledger.
In particular the largest permissible root count is used only in
deterministic error budgets, never in the probability's leading power. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
open Filter
open scoped Topology BigOperators

theorem uniform_shock_factor_le {r m : ℕ} (hr : r ≤ m)
    {eta X X₀ Y Y₀ Z Z₀ R R₀ Q : ℝ}
    (he : 0 ≤ eta) (hX : 0 ≤ X) (hXX : X ≤ X₀) (hX₀ : X₀ < 1)
    (hY : 0 ≤ Y) (hYY : Y ≤ Y₀) (hY₀ : Y₀ ≤ 1)
    (hZ : 0 ≤ Z) (hZZ : Z ≤ Z₀) (hZ₀ : Z₀ ≤ 1)
    (hR : R ≤ R₀) (hQ : 0 ≤ Q) :
    (1+eta)^r*(1+X/(1-X)) + (r+1:ℝ)*Q*Y^(r+1) + Z^(r+1) + R ≤
      (1+eta)^m*(1+X₀/(1-X₀)) + (m+1:ℝ)*Q*Y₀ + Z₀ + R₀ := by
  have hX' : X < 1 := hXX.trans_lt hX₀
  have hF : X/(1-X) ≤ X₀/(1-X₀) := by
    rw [div_le_div_iff₀ (by linarith : 0 < 1-X) (by linarith : 0 < 1-X₀)]
    nlinarith only [hXX]
  have hFirst := mul_le_mul (pow_le_pow_right₀ (by linarith : 1 ≤ 1+eta) hr)
    (add_le_add_right hF 1) (add_nonneg zero_le_one (div_nonneg hX (by linarith))) (by positivity)
  have hSecond : (r+1:ℝ)*Q*Y^(r+1) ≤ (m+1:ℝ)*Q*Y₀ := by
    have hp := (nonnegative_variable_power_le_base hY (hYY.trans hY₀) r).trans hYY
    have hR : (r:ℝ) ≤ m := by exact_mod_cast hr
    exact mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_left hR 1) hQ) hp
      (pow_nonneg hY _) (by positivity)
  have hThird := (nonnegative_variable_power_le_base hZ (hZZ.trans hZ₀) r).trans hZZ
  exact add_le_add (add_le_add (add_le_add hFirst hSecond) hThird) hR

set_option maxHeartbeats 550000 in
theorem normalized_ledger_nominal_uniform (n r a D B N m : ℕ) (hr : r ≤ m)
    {P C p d eta X Y Z R : ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hp : 0 ≤ p) (hd : 0 < d) (he : 0 ≤ eta) (hcal : d = (n:ℝ)*p^2)
    (hX : p*normalExtraFactor n r a D p d eta*(1+2*d)^(2*a+12) ≤ X) (hX₁ : X < 1)
    (hY : p*capExtraFactor n r a D p d eta*(1+2*d) ≤ Y) (hY₁ : Y ≤ 1)
    (hZ : p*(2*(r:ℝ))^2*(1+2*d) ≤ Z) (hZ₁ : Z ≤ 1)
    (hR : ((N:ℝ)*(3*(B:ℝ))^D)/((D.factorial:ℝ)*benchmark d 1^r) ≤ R)
    (hMain : P ≤
      C*p^r*((1+eta)*benchmark d 1)^r +
      (∑ z : NormalID n r a D, (C*p^normalSize z)*normalPrice d eta z) +
      (∑ z : CappedID n r a D (r+1), (C*p^cappedSize z)*cappedPrice d eta z) +
      C*p^(r+(r+1))*(2*(r:ℝ))^(2*(r+1)) +
      C*p^r*((N:ℝ)*(3*(B:ℝ))^D/(D.factorial:ℝ))) :
    P ≤ C*((1+eta)^m*(1+X/(1-X))+(m+1:ℝ)*d*Y+Z+R)*
      ((Real.sqrt (2*(n:ℝ)))⁻¹)^r := by
  have hN0 : 0 ≤ normalExtraFactor n r a D p d eta := by
    have hw : 0 ≤ codeWidth r a D := by unfold codeWidth; positivity
    unfold normalExtraFactor
    positivity
  have hC0 : 0 ≤ capExtraFactor n r a D p d eta := by
    have hw : 0 ≤ codeWidth r a D := by unfold codeWidth; positivity
    unfold capExtraFactor
    positivity
  have hX₀ : 0 ≤ p*normalExtraFactor n r a D p d eta*(1+2*d)^(2*a+12) := by positivity
  have hY₀ : 0 ≤ p*capExtraFactor n r a D p d eta*(1+2*d) := by positivity
  have hZ₀ : 0 ≤ p*(2*(r:ℝ))^2*(1+2*d) := by positivity
  have hR₀ : 0 ≤ R := by
    have hb := (benchmark_pos hd.le (by norm_num : (0:ℝ) ≤ 1)).le
    exact (by positivity : 0 ≤ ((N:ℝ)*(3*(B:ℝ))^D)/((D.factorial:ℝ)*benchmark d 1^r)).trans hR
  have hb : 0 ≤ (1+eta)^m*(1+X/(1-X))+(m+1:ℝ)*d*Y+Z+R := by
    have hXX := hX₀.trans hX
    have hYY := hY₀.trans hY
    have hZZ := hZ₀.trans hZ
    have hXX₁ : 0 ≤ 1-X := by linarith
    positivity
  have hf := normalized_code_ledger n r a D B N hC hp hd he hMain (hX.trans_lt hX₁)
  have hBound := uniform_shock_factor_le hr he hX₀ hX hX₁ hY₀ hY hY₁ hZ₀ hZ hZ₁ hR hd.le
  have hSq := benchmark_density_le_nominal (p:=p) (show (0:ℝ) < (n:ℝ) by exact_mod_cast hn)
  rw [← hcal] at hSq
  have hBench : 0 ≤ p*benchmark d 1 := mul_nonneg hp
    (benchmark_pos hd.le (by norm_num : (0:ℝ) ≤ 1)).le
  rw [← hcal] at hf
  calc
    P ≤ _ := hf
    _ ≤ C*(p*benchmark d 1)^r*((1+eta)^m*(1+X/(1-X))+(m+1:ℝ)*d*Y+Z+R) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm C]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBench hSq r) (mul_nonneg hC hb)

theorem uniform_nominal_bracket_tends_one {I : Type*} {l : Filter I}
    (C eta X Y Z R Q : I → ℝ) (r : I → ℕ)
    (hη : ∀ᶠ i in l, 0 ≤ eta i)
    (hC : Tendsto C l (𝓝 1)) (hηr : Tendsto (fun i => (r i:ℝ)*eta i) l (𝓝 0))
    (hX : Tendsto X l (𝓝 0)) (hQY : Tendsto (fun i => (r i+1:ℝ)*Q i*Y i) l (𝓝 0))
    (hZ : Tendsto Z l (𝓝 0)) (hR : Tendsto R l (𝓝 0)) :
    Tendsto (fun i => C i*((1+eta i)^(r i)*(1+X i/(1-X i))+(r i+1:ℝ)*Q i*Y i+Z i+R i))
      l (𝓝 1) := by
  have hE : Tendsto (fun i => Real.exp ((r i:ℝ)*eta i)) l (𝓝 1) := by
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp hηr
  have hP : Tendsto (fun i => (1+eta i)^(r i)) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    · filter_upwards [hη] with i hi
      exact one_le_pow₀ (by linarith) 
    · filter_upwards [hη] with i hi
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp (eta i)) _
  have h1 : Tendsto (fun i => 1-X i) l (𝓝 (1:ℝ)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub hX)
  have hT : Tendsto (fun i => 1+X i/(1-X i)) l (𝓝 (1:ℝ)) := by
    have hRaw := ((tendsto_const_nhds (x := (1:ℝ))).add
      (hX.div h1 (by norm_num)))
    simp only [zero_div,add_zero] at hRaw
    exact hRaw
  simpa only [mul_one,add_zero] using hC.mul ((((hP.mul hT).add hQY).add hZ).add hR)

end JSP960.BookJointSurvival.Timeline

