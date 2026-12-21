module

public import Response.SATModel.Roll
@[expose] public section
noncomputable section
namespace Response.SATModel.Upper
open Finset Real
open scoped BigOperators

variable {n m : ℕ} {q : ℝ}

def thinning (k : ℕ) (g : ℕ → ℝ) : ℕ → ℝ :=
  (fun f i => (2/3:ℝ)*f i + (1/3:ℝ)*f (i+1))^[k] g

theorem thinning_step (k : ℕ) (g : ℕ → ℝ) (i : ℕ) :
    thinning (k+1) g i = (2/3:ℝ)*thinning k g i + (1/3:ℝ)*thinning k g (i+1) :=
  by unfold thinning; rw [Function.iterate_succ_apply']

/-- One fresh complete constraint with probability 1/3. The mean over
real formulas is taken *after* applying the transition. -/
theorem real_clock (n k m : ℕ) :
    (𝔼 F : Formula n m, dash k (fun E => pressure q E (clear (Lit n))) (violations F)) =
      thinning k (fixedMean n) m * log (1-q) := by
  induction k generalizing m with
  | zero =>
    simp only [dash,thinning,Function.iterate_zero_apply,pressure_off,fixedMean,expect_mul]
  | succ k ih =>
    let f := fun F : Formula n (m+1) =>
      dash k (fun E => pressure q E (clear (Lit n))) (violations F)
    have h : (𝔼 F : Formula n m, 𝔼 c : Clause n, f (insertClause c F)) =
        thinning k (fixedMean n) (m+1) * log (1-q) := by
      rw [expect_comm, ← ih (m+1),expect_cons f]
      rfl
    simp only [dash_tail,fullStep,charge_insert,expect_add_distrib,← mul_expect,ih]
    unfold f at h
    rw [h,thinning_step]
    ring

theorem binomial_deviation (hn : 0 < n) (k i j : ℕ) :
    (thinning k (fixedMean n) i - fixedMean n j)^2 ≤
      ((i:ℝ)+k/3-j)^2 + 2*(k:ℝ)/9 := by
  induction k generalizing i with
  | zero =>
    simpa [thinning] using sq_le_sq.mpr (fixedMean_lipschitz hn i j)
  | succ k ih =>
    rw [thinning_step,Nat.cast_succ]
    have h := ih (i+1)
    rw [Nat.cast_succ] at h
    linarith only [ih i,h,sq_nonneg (thinning k (fixedMean n) i - thinning k (fixedMean n) (i+1))]

theorem real_endpoint (hn : 0 < n) (m : ℕ) :
    dash (3*m) (fun E : Cost n => pressure q E (clear (Lit n))) 0 =
      thinning (3*m) (fixedMean n) 0 * log (1-q) ∧
    (thinning (3*m) (fixedMean n) 0 - fixedMean n m)^2 ≤ 2*(m:ℝ)/3 := by
  have hh (F : Formula n 0) : violations F = 0 := by
    ext x
    simp [violations]
  constructor
  · simpa only [hh,Fintype.expect_const] using (real_clock (q := q) n (3*m) 0)
  · have h := binomial_deviation hn (3*m) 0 m
    rw [Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat] at h
    linarith only [h]

#print axioms real_endpoint
end Response.SATModel.Upper
