module

public import BookJointSurvivalParameterClose
@[expose] public section

/-! Changing the cardinality bound used to pay the prefix spread does
not change the probability scale assigned to any fixed seed. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.SpreadFromGuard
open scoped BigOperators

theorem bookSupportCap_mono {r m : ℕ} (h : r ≤ m) (a D : ℕ) :
    bookSupportCap r a D ≤ bookSupportCap m a D := by
  unfold bookSupportCap
  have hM := Nat.add_le_add_right h 1
  have hn := Nat.add_le_add_right (Nat.mul_le_mul_right D
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2*a+15) hM))) 1
  exact Nat.add_le_add (Nat.add_le_add h hM) (Nat.mul_le_mul_left 2 hn)

theorem spreadLoss_mono_cap {m n : ℕ} (h : m ≤ n) {Y δ : ℝ} (hY : 0 < Y) :
    spreadLoss m Y δ ≤ spreadLoss n Y δ := by
  unfold spreadLoss
  exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)) _

theorem uniformSpreadMultiplier_mono_cap {m n : ℕ} (h : m ≤ n) (steps : ℕ) {Y δ m₀ : ℝ}
    (hY : 0 < Y) (hδ : 0 ≤ δ) (hm : 0 < m₀-3*(steps:ℝ)) :
    uniformSpreadMultiplier m steps Y δ m₀ ≤ uniformSpreadMultiplier n steps Y δ m₀ := by
  unfold uniformSpreadMultiplier
  apply Real.exp_le_exp.mpr
  have hL : 0 ≤ Real.log m₀-Real.log (m₀-3*(steps:ℝ)) := by
    have hS := Nat.cast_nonneg (α := ℝ) steps
    exact sub_nonneg.mpr (Real.log_le_log hm (by linarith))
  have hε : 0 ≤ spreadLoss m Y δ := by unfold spreadLoss; positivity
  refine mul_le_mul (by exact_mod_cast h) ?_ (by positivity) (Nat.cast_nonneg _)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (spreadLoss_mono_cap h hY) hL) _

noncomputable def actualFiniteLedger (n r a D B N : ℕ) (C p d eta : ℝ) : ℝ :=
  C*p^r*((1+eta)*benchmark d 1)^r +
  (∑ z : NormalID n r a D, (C*p^normalSize z)*normalPrice d eta z) +
  (∑ z : CappedID n r a D (r+1), (C*p^cappedSize z)*cappedPrice d eta z) +
  C*p^(r+(r+1))*(2*(r:ℝ))^(2*(r+1)) +
  C*p^r*((N:ℝ)*(3*(B:ℝ))^D/(D.factorial:ℝ))

theorem actualFiniteLedger_mono_C (n r a D B N : ℕ)
    {C C' p d eta : ℝ} (hC : C ≤ C') (hp : 0 ≤ p) (hd : 0 < d) (hη : 0 ≤ eta) :
    actualFiniteLedger n r a D B N C p d eta ≤ actualFiniteLedger n r a D B N C' p d eta := by
  unfold actualFiniteLedger
  have hSeed : C*p^r ≤ C'*p^r := mul_le_mul_of_nonneg_right hC (by positivity)
  have hQ : 0 ≤ benchmark d 1 := (benchmark_pos hd.le (by norm_num : (0:ℝ) ≤ 1)).le
  have hz := mul_le_mul_of_nonneg_right hSeed (show 0 ≤ ((1+eta)*benchmark d 1)^r by positivity)
  have hN : (∑ z : NormalID n r a D, (C*p^normalSize z)*normalPrice d eta z) ≤
      ∑ z : NormalID n r a D, (C'*p^normalSize z)*normalPrice d eta z :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hp _)) (normalPrice_nonneg hd hη z)
  have hb : (∑ z : CappedID n r a D (r+1), (C*p^cappedSize z)*cappedPrice d eta z) ≤
      ∑ z : CappedID n r a D (r+1), (C'*p^cappedSize z)*cappedPrice d eta z :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hp _)) (cappedPrice_nonneg hd hη z)
  have hI := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (pow_nonneg hp (r+(r+1))))
    (show 0 ≤ (2*(r:ℝ))^(2*(r+1)) by positivity)
  have hT := mul_le_mul_of_nonneg_right hSeed
    (show 0 ≤ (N:ℝ)*(3*(B:ℝ))^D/(D.factorial:ℝ) by positivity)
  exact add_le_add (add_le_add (add_le_add (add_le_add hz hN) hb) hI) hT

end JSP960.BookJointSurvival.Timeline

