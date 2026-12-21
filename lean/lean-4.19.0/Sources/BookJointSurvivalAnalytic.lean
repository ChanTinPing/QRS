module

public import BookJointSurvivalLedger
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section

/-!
# Numerical estimates for the rare-event ledger

These bounds implement the polynomial-to-exponential summation, local
candidate omissions, and raw-depth/factorial normalization. Any stochastic
inputs to their use (independent private factors, or labeled skeleton
weights) are still separate.
-/

namespace JSP960.BookJointSurvival
open scoped BigOperators

private theorem sum_power_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    (∑ j ∈ Finset.range M, x^j / (j.factorial : ℝ)) ≤ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable x).sum_le_tsum _
    (fun _ _ => by positivity)

/-- Pay a polynomial of degree b in the total skeleton size, without
paying exp(R) in the number of preset roots. This is important when
b is fixed and R is logarithmic in the host order. -/
theorem polynomial_exponential_envelope {R x : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x)
    (b M : ℕ) :
    (∑ m ∈ Finset.range M,
      (R+(m : ℝ))^b * x^m/(m.factorial : ℝ)) ≤
      R^b * (b.factorial : ℝ) * Real.exp 1 * Real.exp (Real.exp 1*x) := by
  have hB : (0 : ℝ) ≤ b.factorial := by positivity
  have hCmp (m : ℕ) : (R+(m : ℝ))^b ≤ R^b*(b.factorial : ℝ)*Real.exp (1+m) := by
    have hX : (0 : ℝ) ≤ 1+m := by positivity
    have hF := (div_le_iff₀ (show (0 : ℝ) < b.factorial by positivity)).mp
      (Real.pow_div_factorial_le_exp _ hX b)
    have hm := mul_nonneg (show (0:ℝ) ≤ R-1 by linarith) (Nat.cast_nonneg (α := ℝ) m)
    have hR' : R+(m : ℝ) ≤ R*(1+m) := by nlinarith only [hm]
    calc
      _ ≤ (R*(1+m))^b := pow_le_pow_left₀ (by positivity) hR' _
      _ = R^b*(1+m)^b := mul_pow ..
      _ ≤ R^b*(Real.exp (1+m)*(b.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hF (pow_nonneg (by linarith) _)
      _ = _ := by ring
  calc
    _ ≤ ∑ m ∈ Finset.range M, (R^b*(b.factorial : ℝ)*Real.exp 1) *
        ((Real.exp 1*x)^m/(m.factorial : ℝ)) := by
      refine Finset.sum_le_sum fun m _ => ?_
      calc
        _ ≤ (R^b*(b.factorial : ℝ)*Real.exp (1+m))*x^m/(m.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hCmp m) (pow_nonneg hx _)) (by positivity)
        _ = _ := by
          rw [Real.exp_add,show Real.exp (m : ℝ) = (Real.exp 1)^m by
            simpa only [mul_one] using Real.exp_natCast_mul m 1,mul_pow]
          ring
    _ = _ * (∑ m ∈ Finset.range M, (Real.exp 1*x)^m/(m.factorial : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_power_factorial_le_exp (by positivity) _) (by positivity)

/-- Product lower bound for failure of independent private candidate
slots, permitting distinct hit probabilities. -/
theorem private_omission_loss {I : Type*} (s : Finset I) (hit : I → ℝ)
    (hHit : ∀ i ∈ s, 0 ≤ hit i ∧ hit i ≤ 1) :
    1-(∑ i ∈ s, hit i) ≤ ∏ i ∈ s, (1-hit i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := hHit i (by simp)
    have hRest : ∀ j ∈ s, 0 ≤ hit j ∧ hit j ≤ 1 := fun j hj =>
      hHit j (Finset.mem_insert_of_mem hj)
    have hs0 : 0 ≤ ∑ j ∈ s, hit j := Finset.sum_nonneg (fun j hj => (hRest j hj).1)
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    calc
      _ ≤ (1-hit i)*(1-∑ j ∈ s, hit j) := by nlinarith [mul_nonneg h.1 hs0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hRest) (sub_nonneg.mpr h.2)

theorem private_cost_after_omissions {I : Type*} (s : Finset I) (hit : I → ℝ)
    {z : ℝ} (hz : 0 ≤ z) (hHit : ∀ i ∈ s, 0 ≤ hit i ∧ hit i ≤ 1)
    (hSum : (∑ i ∈ s, hit i) < 1) :
    z / (∏ i ∈ s, (1-hit i)) ≤ z / (1-∑ i ∈ s, hit i) :=
  div_le_div_of_nonneg_left hz (sub_pos.mpr hSum) (private_omission_loss s hit hHit)

/-- The depth error, after dividing by q^r, stays exponentially small
in half the raw depth if B^2 ≪ depth. This deliberately uses only a
very crude elementary factorial estimate. -/
theorem relative_raw_depth_factorial_bound {q L B : ℝ} (hq : 0 < q)
    (hqL : 1 ≤ q*L) (r s : ℕ)
    (hSmall : B^2 ≤ (s+1 : ℝ)/2) :
    (r : ℝ)*B^(2*s) / (((2*s).factorial : ℝ)*q^r) ≤
      (r : ℝ)*L^r*(1/2 : ℝ)^s := by
  have hFac : ((s.factorial : ℝ) * (s+1 : ℝ)^s) ≤ ((2*s).factorial : ℝ) := by
    have hn : s.factorial * (s+1)^s ≤ (2*s).factorial := by
      simpa only [two_mul] using (Nat.factorial_mul_pow_le_factorial (m := s) (n := s))
    exact_mod_cast hn
  have hFac' : (s+1 : ℝ)^s ≤ ((2*s).factorial : ℝ) := by
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos s)).trans hFac
  have hRate : B^(2*s) ≤ ((2*s).factorial : ℝ)*(1/2 : ℝ)^s := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg B) hSmall s).trans ?_
    rw [div_pow,show (1/2 : ℝ)^s = 1/(2:ℝ)^s by rw [div_pow,one_pow]]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hFac' (by positivity)
  have hRoot : 1 ≤ L^r*q^r := by
    rw [← mul_pow,mul_comm]
    exact one_le_pow₀ hqL
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ (r : ℝ)*(((2*s).factorial : ℝ)*(1/2 : ℝ)^s) :=
      mul_le_mul_of_nonneg_left hRate (by positivity)
    _ ≤ ((r : ℝ)*(((2*s).factorial : ℝ)*(1/2 : ℝ)^s))*(L^r*q^r) :=
      le_mul_of_one_le_right (by positivity) hRoot
    _ = _ := by ring

end JSP960.BookJointSurvival

