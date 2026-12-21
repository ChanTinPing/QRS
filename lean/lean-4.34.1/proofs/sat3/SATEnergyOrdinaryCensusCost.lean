module

public import Response.ERLower.CountEntropy
@[expose] public section

/-! A finite census probability bound for bounded signed occurrence profiles. -/

open Real Finset
open scoped BigOperators
noncomputable section
namespace Response.SATModel.CensusReturn

open Response.ERLower.PairingOrbit

variable {A : Type*} [Fintype A]

/-- The total entropy cost of the empirical census against the supplied reference masses.
The reference may retain only the finite support used by the census. -/
def censusCost (k : A → ℕ) (p : A → ℝ) : ℝ :=
  (∑ a, (xlog (k a) - (k a : ℝ) * log (p a))) - xlog (∑ a, k a)

/-- Multinomial census mass before conditioning on the total number of occurrences. -/
def censusWeight (k : A → ℕ) (p : A → ℝ) : ℝ :=
  (((∑ a, k a).factorial : ℕ) : ℝ) / (∏ a, ((k a).factorial : ℝ)) *
    ∏ a, p a ^ k a

theorem censusWeight_pos (k : A → ℕ) (p : A → ℝ) (hp : ∀ a, 0 < p a) :
    0 < censusWeight k p := by
  unfold censusWeight
  refine mul_pos (div_pos ?_ ?_) (prod_pos fun a _ => pow_pos (hp a) _)
  · exact_mod_cast Nat.factorial_pos _
  · exact prod_pos fun a _ => by exact_mod_cast Nat.factorial_pos (k a)

theorem log_censusWeight (k : A → ℕ) (p : A → ℝ) (hp : ∀ a, 0 < p a) :
    log (censusWeight k p) =
      -censusCost k p + errFact (∑ a, k a) - ∑ a, errFact (k a) := by
  have hf (a : A) : (0 : ℝ) < (k a).factorial := by
    exact_mod_cast Nat.factorial_pos (k a)
  have hN : (0 : ℝ) < (∑ a, k a).factorial := by
    exact_mod_cast Nat.factorial_pos (∑ a, k a)
  have hprod : 0 < ∏ a, ((k a).factorial : ℝ) := prod_pos fun a _ => hf a
  have hpow : 0 < ∏ a, p a ^ k a := prod_pos fun a _ => pow_pos (hp a) _
  unfold censusWeight
  rw [log_mul (div_pos hN hprod).ne' hpow.ne', log_div hN.ne' hprod.ne',
    log_prod (fun a _ => (hf a).ne'), log_prod (fun a _ => (pow_pos (hp a) (k a)).ne')]
  simp_rw [log_pow]
  unfold censusCost errFact logFact
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, Nat.cast_sum]
  ring

/-- The entropy cost is charged once, up to one logarithmic loss per type. -/
theorem exp_censusCost_le_weight (k : A → ℕ) (p : A → ℝ) (hp : ∀ a, 0 < p a) :
    exp (-censusCost k p - (Fintype.card A : ℝ) *
      (1 + log ((↑(∑ a, k a) : ℝ) + 1))) ≤ censusWeight k p := by
  rw [← exp_log (censusWeight_pos k p hp), exp_le_exp, log_censusWeight k p hp]
  have h (a : A) := (errFact_bounded (single_le_sum (f := k) (fun i _ => Nat.zero_le (k i))
    (mem_univ a))).2
  have hc := sum_le_sum (fun a (_ : a ∈ (univ : Finset A)) => h a)
  rw [sum_const, card_univ, nsmul_eq_mul] at hc
  linarith [errFact_nonneg (∑ a, k a)]

/-- The entropy cost is the total population times the per-owner relative entropy
on the finite retained support, with zero counts interpreted by continuity. -/
theorem censusCost_scaled (k : A → ℕ) (p : A → ℝ) {n : ℕ}
    (hk : ∑ a, k a = n) (hn : 0 < n) :
    censusCost k p = (n : ℝ) *
      ∑ a, ((k a : ℝ) / n) * (log ((k a : ℝ) / n) - log (p a)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt (a : A) : (n : ℝ) *
      (((k a : ℝ) / n) * (log ((k a : ℝ) / n) - log (p a))) =
      (xlog (k a) - (k a : ℝ) * log (p a)) - (k a : ℝ) * log n := by
    by_cases h : k a = 0
    · simp [h, xlog]
    have h' : (k a : ℝ) ≠ 0 := by exact_mod_cast h
    rw [log_div h' hn'.ne', ← mul_assoc]
    have ht : (n : ℝ) * ((k a : ℝ)/n) = k a := by field_simp
    rw [ht]
    unfold xlog
    ring
  symm
  rw [mul_sum]
  simp_rw [hpt]
  rw [sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, hk, censusCost, hk, xlog]

theorem positive_excess_pays_entropy {q p d : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1)
    (hp : 0 < p) (hd : 0 ≤ d) (h : q ≤ p + d) :
    q * (log q - log p) ≤ d/p := by
  by_cases hz : q = 0
  · simp [hz, div_nonneg hd hp.le]
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
  have he : (p+d)/p - 1 = d/p := by field_simp; ring
  rw [← log_div hz hp.ne']
  have hl := (log_le_sub_one_of_pos (div_pos hq' hp)).trans
    (sub_le_sub_right (div_le_div_of_nonneg_right h hp.le) (1:ℝ))
  rw [he] at hl
  exact (mul_le_mul_of_nonneg_left hl hq).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (div_nonneg hd hp.le))

/-- Only increases in the type frequencies need to be charged. This permits the
two singleton classes from high-degree splitting to carry the entire excess,
while deleted isolates and removed high-degree types cost nothing. -/
theorem censusCost_le_positive_excess (k : A → ℕ) (p gain : A → ℝ) {n : ℕ}
    (hk : ∑ a, k a = n) (hn : 0 < n)
    (hp : ∀ a, 0 < p a) (hd : ∀ a, 0 ≤ gain a)
    (hh : ∀ a, (k a : ℝ) / n ≤ p a + gain a) :
    censusCost k p ≤ (n : ℝ) * ∑ a, gain a / p a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hka (a : A) : k a ≤ n := by
    rw [← hk]
    exact single_le_sum (f := k) (fun b _ => Nat.zero_le (k b)) (mem_univ a)
  rw [censusCost_scaled k p hk hn]
  apply mul_le_mul_of_nonneg_left _ hn'.le
  apply sum_le_sum
  intro a _
  exact positive_excess_pays_entropy (by positivity)
    ((div_le_one hn').mpr (by exact_mod_cast hka a)) (hp a) (hd a) (hh a)

end Response.SATModel.CensusReturn
#print axioms Response.SATModel.CensusReturn.exp_censusCost_le_weight

#print axioms Response.SATModel.CensusReturn.censusCost_le_positive_excess
