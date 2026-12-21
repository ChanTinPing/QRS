module

public import Response.SATSign.SchurBounds
public import Response.SATSign.PriorPowers
public import Mathlib.Algebra.Polynomial.Degree.Support
@[expose] public section

namespace Response.SATSign.Schur
open Finset Polynomial MeasureTheory Response.ER

private theorem coeff_one_sub (n k : ℕ) :
    ((1-X : ℝ[X])^n).coeff k = (n.choose k : ℝ)*(-1 : ℝ)^k := by
  rw [show (1-X:ℝ[X]) = -(X+C (-1)) by simp; ring,neg_pow,
    show (-1:ℝ[X]) = C (-1) by simp,← map_pow,coeff_C_mul,coeff_X_add_C_pow]
  by_cases hk : k≤n
  · have hp : (-1:ℝ)^n = (-1)^k * (-1)^(n-k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have aux : (-1:ℝ)^(n-k) * (-1)^(n-k) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hp]
    linear_combination ((-1:ℝ)^k*(n.choose k:ℝ)) * aux
  · have hz : (n.choose k : ℝ) = 0 := by simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
    simp [hz]

noncomputable def bernPolynomial (a : ℕ) (val : ℕ → ℤ) (shift : ℕ) : ℝ[X] :=
  ∑ t ∈ range (a+1), C ((val t : ℝ)*(a.choose t : ℝ)) * X^(t+shift) * (1-X)^(a-t)

theorem bernPolynomial_eval (a : ℕ) (val : ℕ → ℤ) (shift : ℕ) (x : ℝ) :
    (bernPolynomial a val shift).eval x =
      ∑ t ∈ range (a+1), (val t : ℝ)*(a.choose t : ℝ)*x^(t+shift)*(1-x)^(a-t) := by
  simp [bernPolynomial,eval_finsetSum]

private theorem cast_sum_range (n : ℕ) (f : ℕ → ℚ) :
    (((List.range n).map f).sum : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem bernPolynomial_coeff (a : ℕ) (val : ℕ → ℤ) (shift j : ℕ) :
    (bernPolynomial a val shift).coeff j = (coeff a val shift j : ℝ) := by
  classical
  unfold bernPolynomial coeff
  simp only [finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',coeff_one_sub]
  by_cases hj : shift≤j
  · simp only [hj,ite_true]
    let i := j-shift
    change ∑ t ∈ range (a+1), (val t:ℝ)*((a.choose t:ℝ) *
        (if t+shift ≤ j then ((a-t).choose (j-(t+shift)):ℝ)*(-1)^(j-(t+shift)) else 0)) = _
    by_cases hi : i≤a
    · rw [ite_eq_left hi, cast_sum_range]
      simp only [Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]
      have hsub : range (i+1) ⊆ range (a+1) := range_mono (by omega)
      rw [← sum_subset hsub (fun t hta hti => by
        simp only [mem_range] at hti
        rw [ite_eq_right (by omega),mul_zero,mul_zero])]
      apply sum_congr rfl
      intro t ht
      have ht' := mem_range.mp ht
      rw [ite_eq_left (by omega),show j-(t+shift)=i-t by omega]
    · rw [ite_eq_right hi]
      push_cast
      apply sum_eq_zero
      intro t ht
      have hta := mem_range.mp ht
      have hch : (a-t).choose (j-(t+shift))=0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      simp [hch]
  · rw [ite_eq_right hj]
    push_cast
    apply sum_eq_zero
    intro t ht
    rw [ite_eq_right (by omega),mul_zero,mul_zero]

theorem bernPolynomial_natDegree_le (a : ℕ) (val : ℕ → ℤ) (shift : ℕ) :
    (bernPolynomial a val shift).natDegree ≤ a+shift := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [bernPolynomial_coeff, coeff, ite_eq_left (by omega), ite_eq_right (by omega)]
  simp

/-- The finite signed coefficients really integrate the binomial test over
the authentic Poisson survival arm. -/
theorem integral_bern (ρ : Law) {rate : ℝ} (hr : 0 ≤ rate)
    (a : ℕ) (val : ℕ → ℤ) (shift : ℕ) (h : a+shift < 12) :
    (∫ x, (bernPolynomial a val shift).eval x.val ∂(Response.SAT.armPrior rate ρ).toMeasure) =
    ∑ j ∈ range 12, (coeff a val shift j : ℝ) * Real.exp (rate*(pairMoment ρ j-1)) := by
  let P := bernPolynomial a val shift
  have hP : P.natDegree < 12 := (bernPolynomial_natDegree_le a val shift).trans_lt h
  have hh : P = ∑ j ∈ range 12, C (P.coeff j) * X^j := by
    simpa only [C_mul_X_pow_eq_monomial] using (as_sum_range_C_mul_X_pow' P hP)
  change (∫ x, P.eval x.val ∂(Response.SAT.armPrior rate ρ).toMeasure) = _
  conv_lhs => rw [hh]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [integral_const_mul,show (∫ x, x.val^j ∂(Response.SAT.armPrior rate ρ).toMeasure) =
      lawMoment (Response.SAT.armPrior rate ρ) j from rfl,armPrior_power hr,bernPolynomial_coeff]
  · intro j _
    exact Response.SAT.compact_int ((continuous_subtypeVal.pow j).const_mul _)

end Response.SATSign.Schur
