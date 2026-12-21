module

public import BookSingleSurvivalFirstNormalization
@[expose] public section

/-! # Polynomial cut: exact finite pool, depth, and witness budgets -/
namespace JSP960.BookSingleSurvival.ThinCutNumerics
open PrefixCompletion OffPathEnvelope
noncomputable section

/-- Rounding the lower pool up loses no more than (k−1)/D in the
falling-factorial base. -/
theorem rounded_pool_toll (D delta : ℝ) (hD : 0 < D)
    (N k : ℕ) (hN : (1-delta)*D ≤ (N:ℝ)) :
    (1-(delta+((k:ℝ)-1)/D))*D ≤ ((N+1-k:ℕ):ℝ) := by
  have hbase : (1-(delta+((k:ℝ)-1)/D))*D = (1-delta)*D+1-(k:ℝ) := by
    field_simp
    ring
  rw [hbase]
  by_cases h : k ≤ N+1
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    linarith
  · have hcast : (N:ℝ)+1 ≤ k := by exact_mod_cast (by omega : N+1 ≤ k)
    exact (show (1-delta)*D+1-(k:ℝ) ≤ 0 by linarith).trans (by positivity)

/-- There is no requirement that the actual maximum codegree be at
most the nominal target D; the relative corridor costs exp(k delta). -/
theorem completion_power_corridor (D delta : ℝ) (hD : 0 ≤ D) (hδ : 0 ≤ delta) (m k : ℕ) :
    (((1+delta)*D)^(k-m)) ≤ Real.exp ((k:ℝ)*delta)*D^(k-m) := by
  have h1 : 0 ≤ 1+delta := by positivity
  have hh' : 1+delta ≤ Real.exp delta := by simpa [add_comm] using Real.add_one_le_exp delta
  have hpow := pow_le_pow_left₀ h1 hh' (k-m)
  have hKm : ((k-m:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.sub_le k m
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (Real.exp delta)^(k-m) := hpow
    _ = Real.exp (((k-m:ℕ):ℝ)*delta) := by rw [Real.exp_natCast_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKm hδ)

/-- Direct log budget for the genuine long-branch witness; choosing
d=ceil(log² n) on a polynomial cut far exceeds this needed log n
bound. This theorem pays the coefficient and normalization exactly. -/
theorem logarithmic_depth_pays_long (D p : ℝ) (hD : 0 ≤ D) (hp : 0 < p) (K d : ℕ)
    (h : Real.log (2/((3:ℝ)/4)^2)+(((3+4*K:ℕ):ℝ))*Real.log (scale D)-Real.log p ≤
      (d:ℝ)*Real.log 2) :
    longBudget D K d ≤ p := by
  have hs := scale_pos hD
  have eq : longBudget D K d = (2/((3:ℝ)/4)^2)*((scale D)^(3+4*K))/(2:ℝ)^d := by
    unfold longBudget
    rw [pow_add]
    ring
  rw [eq]
  have hL : 0 < (2/((3:ℝ)/4)^2)*(scale D)^(3+4*K)/(2:ℝ)^d := by positivity
  apply (Real.log_le_log_iff hL hp).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  linarith

/-- Isolate the only polynomial exponent in the scored lower loss:
if p≤2X/sqrt(n) and D≤4X² with X=n^eta≥1, the factor aside from
k² and bounded spread/completion multipliers is O(X^55/sqrt n).
No actual codegree or shape-tail assertion is hidden in this fact. -/
theorem witness_polynomial_budget (X m D p R S : ℝ) (k : ℕ)
    (hX : 1 ≤ X) (hD0 : 0 ≤ D) (hD : D ≤ 4*X^2)
    (hp0 : 0 ≤ p) (hp : p ≤ 2*X/m) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    8*R*baseBudget D*S*p*(k:ℝ)^2 ≤
      (16 * ((64:ℝ)/((3:ℝ)/4)^2 * (9:ℝ)^27 + 17))*R*S*(X^55/m)*(k:ℝ)^2 := by
  have hX0 : 0 ≤ X := by linarith
  have hX2 : 1 ≤ X^2 := one_le_pow₀ hX
  have hScale : scale D ≤ 9*X^2 := by unfold scale; linarith
  have hh := pow_le_pow_left₀ (scale_pos hD0).le hScale 27
  have hBase : baseBudget D ≤ ((64:ℝ)/((3:ℝ)/4)^2 * (9:ℝ)^27 + 17)*X^54 := by
    have hX54 : 1 ≤ X^54 := one_le_pow₀ hX
    have hh' := add_le_add
      (mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ (64:ℝ)/((3:ℝ)/4)^2))
      (mul_le_mul_of_nonneg_left hX54 (by norm_num : 0 ≤ (17:ℝ)))
    unfold baseBudget
    rw [mul_pow,←pow_mul] at hh'
    convert hh' using 1 <;> ring
  have hPP := mul_le_mul hBase hp hp0 (by positivity)
  have hPos : 0 ≤ 8*R*S*(k:ℝ)^2 := by positivity
  have hF := mul_le_mul_of_nonneg_left hPP hPos
  convert hF using 1 <;> ring

end
end JSP960.BookSingleSurvival.ThinCutNumerics

