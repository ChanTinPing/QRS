module

public import TrueFourCycleEffectiveCoupledLengthTail
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

def effectiveFactorialLengthWeight (a b : ℝ) (p : ℕ×ℕ) : ℝ :=
  (a^p.1/(p.1.factorial:ℝ))*(b^p.2/(p.2.factorial:ℝ))

theorem effective_rectangular_genfun_factorial (s t : Finset ℕ)
    {a b B : ℝ} (ha : 0≤a) (hb : 0≤b) (hB : 0≤B) :
    (∑ p∈s ×ˢ t,B^(p.1+p.2)*effectiveFactorialLengthWeight a b p)≤
      Real.exp (B*(a+b)) := by
  have hZ (c : ℝ) (hc : 0≤c) (U : Finset ℕ) :
      (∑ j∈U,c^j/(j.factorial:ℝ))≤Real.exp c := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial c).sum_le_tsum U (fun i _=>by positivity)
  have hChart (p : ℕ×ℕ) :
      B^(p.1+p.2)*effectiveFactorialLengthWeight a b p =
      ((B*a)^p.1/(p.1.factorial:ℝ))*((B*b)^p.2/(p.2.factorial:ℝ)) := by
    rw [effectiveFactorialLengthWeight,pow_add,mul_pow,mul_pow]
    ring
  simp_rw [hChart]
  rw [Finset.sum_product]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul, mul_add, Real.exp_add]
  exact mul_le_mul (hZ (B*a) (mul_nonneg hB ha) s) (hZ (B*b) (mul_nonneg hB hb) t)
    (Finset.sum_nonneg (fun i _=>by positivity)) (Real.exp_nonneg _)

theorem effective_coupled_factorial_length_price (s t : Finset ℕ) (M : ℕ)
    (f : ℕ×ℕ→ℝ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hF : ∀ p∈s ×ˢ t, |f p|≤effectiveFactorialLengthWeight a b p) :
    |(∑ p∈s ×ˢ t,f p) -
      (∑ p∈(s ×ˢ t).filter (fun p=>p.1+p.2≤M),f p)| ≤
      Real.exp (2*(a+b))/(2:ℝ)^(M+1) := by
  refine (effective_coupled_length_genfun (s ×ˢ t) Prod.fst Prod.snd M f _ hF
    (show (1:ℝ)≤2 by norm_num)).trans ?_
  exact div_le_div_of_nonneg_right (effective_rectangular_genfun_factorial s t (B:=2) ha hb
    (by norm_num)) (by positivity)

#print axioms effective_coupled_factorial_length_price
end
end JSP960.TrueFourCycle
