module

public import BookSingleSurvivalLongBin
public import TerminalDegreeHistoricalRoster
@[expose] public section

/-! Close the dimensionless sums for the one-path old-label and visit
charges. The caller supplies deterministic route counts, so clipping an
adaptive roster before this bound introduces no conditioning on future
priorities. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
noncomputable section

theorem degree_one_path_factorial_sum
    (S : Finset ℕ) {D H A : ℝ} (hD : 0<D) (hH : 0≤H) (hH' : H≤2*D) (hA : 0≤A)
    (f : ℕ→ℝ)
    (hf : ∀ d∈S,f d≤ A*(scale D)^3*coeff (4*H*timeBudget D) d) :
    (∑ d∈S,f d) ≤ A*(scale D)^7 := by
  have hT := JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD
  have h0 : 0≤4*H*timeBudget D := by positivity
  have hb : 4*H*timeBudget D≤4*Real.log (scale D) := by
    calc
      _≤(8*D)*timeBudget D := mul_le_mul_of_nonneg_right (by linarith) hT
      _=_ := by
        unfold timeBudget scale
        field_simp
        ring
  have hExp : Real.exp (4*H*timeBudget D)≤(scale D)^4 := by
    refine (Real.exp_le_exp.mpr hb).trans_eq ?_
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,Real.exp_log (scale_pos hD.le)]
  have hScale : 0≤A*(scale D)^3 := mul_nonneg hA (pow_nonneg (scale_pos hD.le).le _)
  calc
    _≤∑ d∈S,A*(scale D)^3*coeff (4*H*timeBudget D) d := sum_le_sum hf
    _=A*(scale D)^3*(∑ d∈S,coeff (4*H*timeBudget D) d) := by rw [mul_sum]
    _≤A*(scale D)^3*Real.exp (4*H*timeBudget D) :=
      mul_le_mul_of_nonneg_left (finite_coeff_le_exp S h0) hScale
    _≤A*(scale D)^3*(scale D)^4 := mul_le_mul_of_nonneg_left hExp hScale
    _=_ := by ring

theorem degree_three_debts_numerical
    {D c1 c2 c3 : ℝ} (hD : 1≤D) (h1 : 0≤c1) (h2 : 0≤c2)
    {a : ℝ} (ha : a≤c1/D^35+c2*(D^14/D^43)+c3/D^4) :
    a≤(c1+c2+c3)/D^4 := by
  have h0 : 0<D := by linarith
  have h35 : D^4 ≤ D^35 := pow_le_pow_right₀ hD (by norm_num)
  have h29 : D^4 ≤ D^29 := pow_le_pow_right₀ hD (by norm_num)
  have hh : D^14/D^43=1/D^29 := by
    rw [show (43:ℕ)=14+29 by decide,pow_add]
    field_simp
  rw [hh,mul_one_div] at ha
  refine ha.trans ?_
  rw [add_div,add_div]
  exact add_le_add_left (add_le_add (div_le_div_of_nonneg_left h1 (pow_pos h0 _) h35)
     (div_le_div_of_nonneg_left h2 (pow_pos h0 _) h29)) _

#print axioms degree_one_path_factorial_sum
#print axioms degree_three_debts_numerical
end
end JSP960.TerminalDegreeAdaptive
