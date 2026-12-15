import ERReportFixed
import Response.SATGraph.Perspective

/-! The countable weak-limit test family really falls in the source's
bounded unit-posterior-test joint comparison, after a fixed rescaling. -/
open scoped BigOperators Classical BoundedContinuousFunction
open Finset Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A]

omit [Fintype A] in
theorem clippedCoord_range (x : A → ℝ) (a : A) :
    clippedCoord a x ∈ Set.Icc (0 : ℝ) 1 := by
  change max 0 (min 1 (x a)) ∈ Set.Icc (0 : ℝ) 1
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

omit [Fintype A] in
theorem clippedCoord_abs (x y : A → ℝ) (a : A) :
    |clippedCoord a x - clippedCoord a y| ≤ |x a - y a| := by
  change |max 0 (min 1 (x a)) - max 0 (min 1 (y a))| ≤ _
  have h (a b c : ℝ) : max |a-a| |b-c| = |b-c| := by simp
  exact ((abs_max_sub_max_le_max _ _ _ _).trans_eq (h _ _ _)).trans
    ((abs_min_sub_min_le_max _ _ _ _).trans_eq (h _ _ _))

def testSize (j : A →₀ ℕ) : ℝ := 1 + ∑ a ∈ j.support, (j a : ℝ)

omit [Fintype A] in
theorem testSize_ge_one (j : A →₀ ℕ) : 1 ≤ testSize j := by
  unfold testSize
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => Nat.cast_nonneg (j a))

omit [Fintype A] in
theorem testSize_pos (j : A →₀ ℕ) : 0 < testSize j :=
  zero_lt_one.trans_le (testSize_ge_one j)

omit [Fintype A] in
private theorem coord_power_abs (j : A →₀ ℕ) (x y : A → ℝ) (a : A) :
    |clippedCoord a x ^ j a - clippedCoord a y ^ j a| ≤ (j a : ℝ) * |x a - y a| := by
  have hx := clippedCoord_range x a
  have hy := clippedCoord_range y a
  have hmax : max |clippedCoord a x| |clippedCoord a y| ≤ 1 := by
    simpa [abs_of_nonneg hx.1, abs_of_nonneg hy.1] using max_le hx.2 hy.2
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  have hh : max |clippedCoord a x| |clippedCoord a y| ^ (j a - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) hmax
  rw [mul_comm (j a : ℝ)]
  exact (mul_le_of_le_one_right (by positivity) hh).trans
    (mul_le_mul_of_nonneg_right (clippedCoord_abs x y a) (by positivity))

omit [Fintype A] in
private theorem report_prod01 {S : Finset A} {f : A → ℝ}
    (hn : ∀ a ∈ S, 0 ≤ f a) (hm : ∀ a ∈ S, f a ≤ 1) : (∏ a ∈ S, f a) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha]
    have h := ih (fun j hj => hn j (mem_insert_of_mem hj))
      (fun j hj => hm j (mem_insert_of_mem hj))
    exact (mul_le_of_le_one_right (hn a (mem_insert_self _ _)) h).trans (hm a (mem_insert_self _ _))

omit [Fintype A] in
private theorem monomial_variation (j : A →₀ ℕ) (x y : A → ℝ) (S : Finset A) :
    |(∏ a ∈ S, clippedCoord a x ^ j a) - (∏ a ∈ S, clippedCoord a y ^ j a)| ≤
      ∑ a ∈ S, |clippedCoord a x ^ j a - clippedCoord a y ^ j a| := by
  have hp (z : A → ℝ) (a : A) : clippedCoord a z ^ j a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (clippedCoord_range z a).1 _, pow_le_one₀ (clippedCoord_range z a).1
      (clippedCoord_range z a).2⟩
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    refine (abs_sub_le _ (clippedCoord a y ^ j a * ∏ b ∈ S, clippedCoord b x ^ j b) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg (prod_nonneg (fun b _ => (hp x b).1)), abs_of_nonneg (hp y a).1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      (report_prod01 (fun b _ => (hp x b).1) (fun b _ => (hp x b).2)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hp y a).2).trans ih)

theorem clippedMonomial_variation (j : A →₀ ℕ) (x y : A → ℝ) :
    |clippedMonomial j x - clippedMonomial j y| ≤ testSize j * ∑ a, |x a - y a| := by
  simp only [clippedMonomial, BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.pow_apply]
  refine (monomial_variation j x y j.support).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun a ha => (coord_power_abs j x y a).trans ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => mul_nonneg (testSize_pos j).le (abs_nonneg _)))
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h := single_le_sum (f := (fun a => (j a : ℝ))) (fun b _ => Nat.cast_nonneg (j b)) ha
  unfold testSize
  linarith only [h]

def unitMonomial (j : A →₀ ℕ) : UnitTest A where
  val x := clippedMonomial j x / testSize j
  bounded x := by
    rw [abs_div, abs_of_pos (testSize_pos j), div_le_one (testSize_pos j)]
    refine le_trans (b := (1 : ℝ)) ?_ (testSize_ge_one j)
    simp only [clippedMonomial, BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.pow_apply]
    have hp (a : A) := clippedCoord_range x a
    rw [abs_of_nonneg (prod_nonneg (fun a _ => pow_nonneg (hp a).1 _))]
    exact report_prod01 (fun a _ => pow_nonneg (hp a).1 _) (fun a _ => pow_le_one₀ (hp a).1 (hp a).2)
  lip x y := by
    rw [← sub_div, abs_div, abs_of_pos (testSize_pos j), div_le_iff₀ (testSize_pos j), mul_comm]
    exact clippedMonomial_variation j x y

def scaledMonomial (j : A →₀ ℕ) : (A → ℝ) →ᵇ ℝ :=
  (testSize j)⁻¹ • clippedMonomial j

theorem scaledMonomial_read (j : A →₀ ℕ) (x : A → ℝ) :
    scaledMonomial j x = (unitMonomial j).val x := by
  simp [scaledMonomial, unitMonomial, div_eq_mul_inv, mul_comm]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.unitMonomial
#print axioms Response.ERLower.ReportFixed.scaledMonomial_read
