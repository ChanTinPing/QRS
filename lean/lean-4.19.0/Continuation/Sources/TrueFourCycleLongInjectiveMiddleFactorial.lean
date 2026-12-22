module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem longInjective_positive_coefficient_growth (m : ℕ) (δ ρ : ℝ)
    (hδ : δ≤1/2) (hρ : 2*ρ≤1) :
    Real.exp (2*((1+2*m:ℕ):ℝ)*δ)+2*ρ ≤ 2*Real.exp 1*(Real.exp 2)^m := by
  have hE := mul_le_mul_of_nonneg_left hδ
    (show 0≤2*((1+2*m:ℕ):ℝ) by positivity)
  have hh : 2*((1+2*m:ℕ):ℝ)*δ≤1+(m:ℝ)*2 := by push_cast at hE ⊢; linarith only [hE]
  have h1 := Real.one_le_exp (show 0≤1+(m:ℝ)*2 by positivity)
  calc
    _ ≤ 2*Real.exp (1+(m:ℝ)*2) := by linarith only [h1,hρ,Real.exp_le_exp.mpr hh]
    _ = _ := by rw [Real.exp_add,Real.exp_natCast_mul]; ring

/-- One nonempty common prefix is paid exactly once in the positive
middle-length fallback. The remaining real factor in h is only h². -/
theorem longInjective_middle_factorial_cell
    (h D S Q Dcount A : ℝ) (hh : 1≤h) (hD0 : 0≤D) (hD : D≤3*h)
    (hS : 0≤S) (hQ : 0≤Q) (_hcount0 : 0≤Dcount) (hA0 : 0≤A) (k a b : ℕ)
    (hcard : Dcount≤9*D^3*(3*D)^(k+a+b))
    (hA : A≤2*Real.exp 1*(Real.exp 2)^(k+1+a+b)*Q*
      ((a+b).choose a:ℝ)*(S/h)^(k+1+a+b)/((k+1+a+b).factorial:ℝ)) :
    Dcount*A ≤
      (486*Real.exp 1*h^2*Q)*((a+b).choose a:ℝ)*
        (9*Real.exp 2*S)^(k+1+a+b)/((k+1+a+b).factorial:ℝ) := by
  let r := k+a+b
  let m := k+1+a+b
  let c := ((a+b).choose a:ℝ)
  have hmr : m=r+1 := by dsimp [m,r];omega
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hc : 0≤c := by positivity
  have hFact : 0<(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hcard' : Dcount≤243*h^3*(9*h)^r := by
    refine hcard.trans ?_
    change 9*D^3*(3*D)^r≤_
    calc
      _ ≤ 9*(3*h)^3*(3*(3*h))^r := by gcongr
      _ = _ := by
        rw [show 3*(3*h)=9*h by ring]
        ring
  let W := 2*Real.exp 1*(Real.exp 2)^m*Q*c*(S/h)^m/(m.factorial:ℝ)
  have hW : 0≤W := by unfold W; positivity
  have hBase : Dcount*A≤(243*h^3*(9*h)^r)*W :=
    mul_le_mul hcard' hA hA0 (by positivity)
  have hPow : (9*h)^r≤(9*h)^m/(9*h) := by
    rw [hmr,pow_succ,mul_div_cancel_right₀ _ (show 9*h≠0 by positivity)]
  have hPow' : (9*h)^r≤(9*h)^m/h :=
    hPow.trans (div_le_div_of_nonneg_left (by positivity) hh0 (by linarith))
  refine hBase.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hPow' (by positivity)) hW).trans_eq ?_)
  change (243*h^3*((9*h)^m/h))*W =
    (486*Real.exp 1*h^2*Q)*c*(9*Real.exp 2*S)^m/(m.factorial:ℝ)
  unfold W
  simp only [mul_pow,div_pow]
  field_simp [hh0.ne', (pow_pos hh0 m).ne', hFact.ne']
  ring

/-- Sum over the split, indexed by the total arm length s; the
nonempty shared trunk has length m-s. -/
theorem longInjective_middle_shape_sum (m : ℕ) :
    (∑ s∈Finset.range m,∑ a∈Finset.range (s+1),s.choose a)≤2^m := by
  simp only [Nat.sum_range_choose]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

end
end JSP960.TrueFourCycle
