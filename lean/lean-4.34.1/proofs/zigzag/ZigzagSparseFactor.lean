module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-! The finite falling-factorial correction in the sparse top-class
extraction. The cubic error remains explicit for a uniform bound when
the number of extracted classes grows with the graph. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def fallLog (x j : ℕ) : ℝ := log ((x.descFactorial j:ℝ)/(x:ℝ)^j)

theorem fallLog_error {x j : ℕ} (hx : 0 < x) (hj : 2*j ≤ x) :
    |fallLog x j + (j:ℝ)*((j:ℝ)-1)/(2*x)| ≤ 2*(j:ℝ)^3/(x:ℝ)^2 := by
  have pos : 0 < (x:ℝ) := by exact_mod_cast hx
  have half : ∀ i ∈ range j, (i:ℝ)/x ≤ 1/2 := by
    intro i hi
    have h : 2*i ≤ x := Nat.le_trans (Nat.mul_le_mul_left _ (mem_range.mp hi).le) hj
    rw [div_le_iff₀ pos]
    have cast : 2*(i:ℝ) ≤ x := by exact_mod_cast h
    linarith
  have rewrite : fallLog x j = ∑ i ∈ range j, log (1-(i:ℝ)/x) := by
    unfold fallLog
    have hprod : (x:ℝ)^j = ∏ _i ∈ range j, (x:ℝ) := by rw [prod_const,card_range]
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hprod, ← prod_div_distrib]
    have factors : (∏ i ∈ range j, ((x-i:ℕ):ℝ)/x) = ∏ i ∈ range j, (1-(i:ℝ)/x) := by
      apply prod_congr rfl
      intro i hi
      have h : i ≤ x := by have hi := mem_range.mp hi; omega
      rw [Nat.cast_sub h, sub_div, div_self pos.ne']
    rw [factors, log_prod]
    exact fun i hi => (show (0:ℝ) < 1-(i:ℝ)/x by linarith [half i hi]).ne'
  have total : (∑ i ∈ range j, (i:ℝ)/x) = (j:ℝ)*((j:ℝ)-1)/(2*x) := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rcases j with _|j
    · simp
    · have hn : (∑ i ∈ range (j+1), i)*2 = (j+1)*j := by simpa using sum_range_id_mul_two (j+1)
      have h := congrArg (fun z : ℕ => (z:ℝ)) hn
      push_cast at h ⊢
      field_simp [pos.ne']
      linarith [h]
  rw [rewrite, ← total, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range j, 2*((i:ℝ)/x)^2 := by
      refine sum_le_sum fun i hi => ?_
      have nn : 0 ≤ (i:ℝ)/x := by positivity
      have v : |(i:ℝ)/x| < 1 := by rw [abs_of_nonneg nn]; linarith [half i hi]
      have err := abs_log_sub_add_sum_range_le v 1
      simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_of_nonneg nn] at err
      rw [add_comm]
      refine err.trans ((div_le_iff₀ (by linarith [half i hi])).mpr ?_)
      nlinarith only [mul_nonneg (sq_nonneg ((i:ℝ)/x)) (show 0 ≤ 1-2*((i:ℝ)/x) by linarith [half i hi])]
    _ ≤ ∑ _ ∈ range j, 2*((j:ℝ)/x)^2 := by
      apply sum_le_sum
      intro i hi
      have h : (i:ℝ)/x ≤ (j:ℝ)/x := div_le_div_of_nonneg_right
        (by exact_mod_cast (mem_range.mp hi).le) pos.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; ring

def topFactorialCorrection (x k b j : ℕ) : ℝ := 2*fallLog k j + j*fallLog x b - fallLog x (b*j)

theorem topFactorialCorrection_exact {x k b j : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hxj : b*j ≤ x) (hxb : b ≤ x) (hkj : j ≤ k) :
    exp (topFactorialCorrection x k b j) =
      ((k.descFactorial j:ℝ)/(k:ℝ)^j)^2 *
        (x.descFactorial b:ℝ)^j/(x.descFactorial (b*j):ℝ) := by
  have pos {n m : ℕ} (h : m ≤ n) : 0 < (n.descFactorial m:ℝ) :=
    by exact_mod_cast Nat.descFactorial_pos.mpr h
  have x' : 0 < (x:ℝ) := by exact_mod_cast hx
  have k' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [topFactorialCorrection, exp_sub, exp_add, show (2:ℝ) = (2:ℕ) by norm_num,
    exp_natCast_mul, exp_natCast_mul, fallLog, fallLog, fallLog,
    exp_log (div_pos (pos hkj) (by positivity)), exp_log (div_pos (pos hxb) (by positivity)),
    exp_log (div_pos (pos hxj) (by positivity)), div_pow, pow_mul]
  simp only [div_pow]
  field_simp

theorem topFactorialCorrection_error {x k b j : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hxj : 2*(b*j) ≤ x) (hxb : 2*b ≤ x) (hkj : 2*j ≤ k) :
    |topFactorialCorrection x k b j - ((b:ℝ)^2/(2*x)-1/k)*(j:ℝ)^2| ≤
      4*(j:ℝ)^3/(k:ℝ)^2 + 2*j*(b:ℝ)^3/(x:ℝ)^2 + 2*((b*j:ℕ):ℝ)^3/(x:ℝ)^2 +
      (j:ℝ)/k + j*(b:ℝ)^2/(2*x) := by
  let e (n m : ℕ) := fallLog n m + (m:ℝ)*((m:ℝ)-1)/(2*n)
  have a : |e k j| ≤ 2*(j:ℝ)^3/(k:ℝ)^2 := fallLog_error hk hkj
  have d : |e x b| ≤ 2*(b:ℝ)^3/(x:ℝ)^2 := fallLog_error hx hxb
  have c : |e x (b*j)| ≤ 2*((b*j:ℕ):ℝ)^3/(x:ℝ)^2 := fallLog_error hx hxj
  have expand : topFactorialCorrection x k b j - ((b:ℝ)^2/(2*x)-1/k)*(j:ℝ)^2 =
      2*e k j + j*e x b - e x (b*j) + (j:ℝ)/k - j*(b:ℝ)^2/(2*x) := by
    unfold topFactorialCorrection e
    push_cast
    ring
  rw [expand, sub_eq_add_neg, sub_eq_add_neg (2*e k j+j*e x b)]
  have h₀ := abs_add_le (2*e k j) ((j:ℝ)*e x b)
  have h₁ := (abs_add_le (2*e k j+j*e x b) (-(e x (b*j)))).trans (add_le_add h₀ le_rfl)
  have h₂ := (abs_add_le (2*e k j+j*e x b + -(e x (b*j))) ((j:ℝ)/k)).trans (add_le_add h₁ le_rfl)
  exact (le_trans ((abs_add_le _ _).trans (add_le_add h₂ le_rfl)) (by
    simp only [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),abs_of_nonneg (show 0 ≤ (j:ℝ)/k by positivity),
      abs_of_nonneg (show 0 ≤ (j:ℝ)*(b:ℝ)^2/(2*x) by positivity)]
    have ha := mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)
    have hd := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) j)
    exact (add_le_add (add_le_add (add_le_add (add_le_add ha hd) c) le_rfl) le_rfl).trans_eq (by ring)))

end Response.Zigzag.Replica.FibreRepair
