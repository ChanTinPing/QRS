module

public import TrueFourCycleCappedMixedSeries
public import TrueFourCycleAbstractSuffixChoices
@[expose] public section

/-! Polynomial-cost double enumeration for a stopped physical
support plus abstract continuation. The two different label prices
are paid against the *same* total ordinary clock factorial, with no
new positive-density assertion on the unregistered suffix. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival
open scoped BigOperators
noncomputable section

theorem split_path_factorial_weight {R x y : ℝ} (hR : 1≤R) (hx : 0≤x) (hy : 0≤y)
    (E b c : ℕ) :
    (R+(b:ℝ)+(c:ℝ))^E*x^b*y^c/((b+c).factorial:ℝ) ≤
      ((R+(b:ℝ))^E*x^b/(b.factorial:ℝ))*((1+(c:ℝ))^E*y^c/(c.factorial:ℝ)) := by
  have hF : (b.factorial:ℝ)*(c.factorial:ℝ)≤((b+c).factorial:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have hP : R+(b:ℝ)+(c:ℝ) ≤ (R+(b:ℝ))*(1+(c:ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show (0:ℝ)≤c by positivity),
      mul_nonneg (show (0:ℝ)≤b by positivity) (show (0:ℝ)≤c by positivity)]
  have hNum : (R+(b:ℝ)+(c:ℝ))^E*x^b*y^c≤
      ((R+(b:ℝ))*(1+(c:ℝ)))^E*x^b*y^c := by
    gcongr
  calc
    _ ≤ (((R+(b:ℝ))*(1+(c:ℝ)))^E*x^b*y^c)/((b+c).factorial:ℝ) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ (((R+(b:ℝ))*(1+(c:ℝ)))^E*x^b*y^c)/((b.factorial:ℝ)*(c.factorial:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hF
    _ = _ := by rw [mul_pow]; ring

theorem split_physical_abstract_factorial_sum
    {R x y : ℝ} (hR : 1≤R) (hx : 0≤x) (hy : 0≤y) (E B C : ℕ) :
    (∑ b∈Finset.range B,∑ c∈Finset.range C,
      (R+(b:ℝ)+(c:ℝ))^E*x^b*y^c/((b+c).factorial:ℝ)) ≤
      (R^E*(E.factorial:ℝ)*Real.exp 1)^2 * Real.exp (Real.exp 1*(x+y)) := by
  let f (b : ℕ) := (R+(b:ℝ))^E*x^b/(b.factorial:ℝ)
  let g (c : ℕ) := (R+(c:ℝ))^E*y^c/(c.factorial:ℝ)
  have hR0 : 0≤R := by linarith
  have hSum : (∑ b∈Finset.range B,∑ c∈Finset.range C,
      (R+(b:ℝ)+(c:ℝ))^E*x^b*y^c/((b+c).factorial:ℝ)) ≤
      (∑ b∈Finset.range B,f b)*(∑ c∈Finset.range C,g c) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    refine (split_path_factorial_weight hR hx hy E b c).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [g]
    gcongr
  refine hSum.trans ?_
  have hL := polynomial_exponential_envelope hR hx E B
  have hP := polynomial_exponential_envelope hR hy E C
  calc
    _ ≤ (R^E*(E.factorial:ℝ)*Real.exp 1*Real.exp (Real.exp 1*x))*
        (R^E*(E.factorial:ℝ)*Real.exp 1*Real.exp (Real.exp 1*y)) :=
      mul_le_mul hL hP (Finset.sum_nonneg (fun c _=>by positivity)) (by positivity)
    _ = _ := by rw [mul_add,Real.exp_add]; ring

end
end JSP960.TrueFourCycle

