module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C Ω : Type*} [Fintype Ω]

theorem subset_poly (A : ℝ) (S : Finset C) :
    (∑ T ∈ S.powerset, A^T.card) = (1+A)^S.card := by
  classical
  simpa using (Finset.prod_one_add (f := fun _ : C => A) S).symm

/-- Only the one-coordinate avoidance probabilities enter this bound. -/
theorem missing_moment [DecidableEq C] (S : Finset C) (M : Ω → Finset C) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (sub : ∀ x, M x ⊆ S)
    {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (avoid : ∀ T ∈ S.powerset, (∑ x, if T ⊆ M x then w x else 0) ≤ r^T.card) :
    (∑ x, w x * A^(M x).card) ≤ exp (S.card * (A*r)) := by
  classical
  calc
    _ ≤ ∑ x, ∑ T ∈ S.powerset, (if T ⊆ M x then w x else 0) * A^T.card := by
      apply Finset.sum_le_sum
      intro x _
      have hi := Finset.single_le_sum
        (f := fun T : Finset C => (if T ⊆ M x then w x else 0) * A^T.card)
        (fun T _ => mul_nonneg (by split <;> simp [hw]) (pow_nonneg hA _))
        (Finset.mem_powerset.mpr (sub x))
      simpa using hi
    _ ≤ ∑ T ∈ S.powerset, (A*r)^T.card := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro T hT
      rw [← Finset.sum_mul,mul_pow,mul_comm (A^T.card)]
      exact mul_le_mul_of_nonneg_right (avoid T hT) (pow_nonneg hA _)
    _ ≤ _ := by
      rw [subset_poly,exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (A*r)]) _

def weightTail (A : ℝ) (n i j : ℕ) : ℝ :=
  if 2*n ≤ i+j then A^(i+j) else 0

theorem tail_point {A z : ℝ} (ha : 1 ≤ A) (hz : 1 ≤ z) (n i j : ℕ) :
    z^n * weightTail A n i j ≤ (z*A^2)^i + (z*A^2)^j := by
  have aa : 0 ≤ A := by linarith
  have zz : 0 ≤ z := by linarith
  unfold weightTail
  split
  · rename_i large
    by_cases h : i ≤ j
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ hz (by omega))
        (pow_le_pow_right₀ ha (by omega)) (by positivity) (by positivity)
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ hz (by omega))
        (pow_le_pow_right₀ ha (by omega)) (by positivity) (by positivity)
  · rw [mul_zero]; positivity

theorem missing_tail [DecidableEq C] (S : Finset C) (M N : Ω → Finset C) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (sm : ∀ x, M x ⊆ S) (sn : ∀ x, N x ⊆ S)
    {A z r : ℝ} (ha : 1 ≤ A) (hz : 1 ≤ z) (hr : 0 ≤ r)
    (am : ∀ T ∈ S.powerset, (∑ x, if T ⊆ M x then w x else 0) ≤ r^T.card)
    (an : ∀ T ∈ S.powerset, (∑ x, if T ⊆ N x then w x else 0) ≤ r^T.card)
    (n : ℕ) :
    z^n * (∑ x, w x * weightTail A n (M x).card (N x).card) ≤
      2 * exp (S.card * (z*A^2*r)) := by
  have zz : 0 ≤ z := by linarith
  have hzA : 0 ≤ z*A^2 := by positivity
  rw [Finset.mul_sum, two_mul]
  refine le_trans ?_ (add_le_add (missing_moment S M w hw sm hzA hr am)
    (missing_moment S N w hw sn hzA hr an))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_left_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (tail_point ha hz _ _ _) (hw x)


section Words
variable {D : Type*} [Fintype D] [DecidableEq C] {d : ℕ}

def missing (S : Finset C) (π : D → C) (w : Fin d → D) :=
  S.filter fun c => ∀ i, π (w i) ≠ c

def wordWeight (p : D → ℝ) (w : Fin d → D) := ∏ i, p (w i)

/-- Exact avoidance probability for an arbitrary projection of a word.
The two projections used for a pair of colours need not be independent. -/
theorem avoid_exact (π : D → C) (p : D → ℝ) {S T : Finset C} (hst : T ⊆ S) :
    (∑ w : Fin d → D, if T ⊆ missing S π w then wordWeight p w else 0) =
      (∑ a, if π a ∈ T then 0 else p a)^d := by
  classical
  have eq := Fintype.prod_sum (fun (_ : Fin d) (a : D) => if π a ∈ T then (0:ℝ) else p a)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : T ⊆ missing S π w
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    exact (ite_eq_right (fun hi => (Finset.mem_filter.mp (h hi)).2 i rfl)).symm
  · rw [ite_eq_right h]
    have hx : ∃ i, π (w i) ∈ T := by
      by_contra! no
      exact h fun c hc => Finset.mem_filter.mpr ⟨hst hc,fun i e => no i (e.symm ▸ hc)⟩
    obtain ⟨i,hi⟩ := hx
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem avoid_bound (π : D → C) (p : D → ℝ) (hp : ∀ a, 0 ≤ p a)
    (norm : ∑ a, p a = 1) {S T : Finset C} (hst : T ⊆ S)
    {b : ℝ} (lower : ∀ i ∈ S, b ≤ ∑ a, if π a = i then p a else 0) :
    (∑ w : Fin d → D, if T ⊆ missing S π w then wordWeight p w else 0) ≤
      exp (-d*b)^T.card := by
  rw [avoid_exact π p hst]
  have cost : (T.card : ℝ)*b ≤ ∑ a, if π a ∈ T then p a else 0 := by
    have l := Finset.sum_le_sum (s := T) fun i hi => lower i (hst hi)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at l
    simpa using l
  have total : (∑ a, if π a ∈ T then 0 else p a) +
      (∑ a, if π a ∈ T then p a else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← norm]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  calc
    _ ≤ exp (-(T.card:ℝ)*b)^d := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => by split <;> simp [hp])
      linarith only [cost,total,add_one_le_exp (-(T.card:ℝ)*b)]
    _ = _ := by rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; ring


theorem avoid_allowed {S U T : Finset C} (π : D → C) (p : D → ℝ)
    (hp : ∀ a, 0 ≤ p a) (norm : ∑ a, p a = 1)
    {b : ℝ} (lower : ∀ i ∈ S, b ≤ ∑ a, if π a = i then p a else 0)
    (_ : T ∈ U.powerset) :
    (∑ w : Fin d → D, if T ⊆ missing S π w then wordWeight p w else 0) ≤
      exp (-d*b)^T.card := by
  by_cases st : T ⊆ S
  · exact avoid_bound π p hp norm st lower
  · have no (w : Fin d → D) : ¬ T ⊆ missing S π w :=
      fun h => st (h.trans (Finset.filter_subset _ _))
    simp only [no, ite_false, Finset.sum_const_zero]
    positivity

theorem word_tail (π σ : D → C) (p : D → ℝ) (hp : ∀ a, 0 ≤ p a)
    (norm : ∑ a, p a = 1) {S T U : Finset C} (su : S ⊆ U) (tu : T ⊆ U)
    {b : ℝ} (lm : ∀ i ∈ S, b ≤ ∑ a, if π a = i then p a else 0)
    (ln : ∀ i ∈ T, b ≤ ∑ a, if σ a = i then p a else 0)
    {A z : ℝ} (ha : 1 ≤ A) (hz : 1 ≤ z) (n : ℕ) :
    z^n * (∑ w : Fin d → D, wordWeight p w *
      weightTail A n (missing S π w).card (missing T σ w).card) ≤
      2 * exp (U.card * (z*A^2*exp (-d*b))) := by
  classical
  apply missing_tail U (missing S π) (missing T σ) (wordWeight p)
    (fun w => Finset.prod_nonneg fun i _ => hp _)
    (fun _ => (Finset.filter_subset _ _).trans su)
    (fun _ => (Finset.filter_subset _ _).trans tu)
    ha hz (exp_pos _).le
  · exact fun _ h => avoid_allowed (d := d) π p hp norm lm h
  · exact fun _ h => avoid_allowed (d := d) σ p hp norm ln h

end Words
end Response.Regular
