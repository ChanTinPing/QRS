module

public import Response.Regular.MarkSquare
public import Response.Regular.NoHardPin
public import Response.Regular.PinScaleBound
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem refined_mark (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z M : ℝ) (I J : Finset (Option C)) :
    let n := ((d+1:ℕ):ℝ)
    let r := I.card+J.card
    let h := hardCount a.1 I + hardCount a.2 J
    let U := pinAvoid p T a z I J
    let E := bareGradient p T a I J
    let D := pinGradient p T a M I J
    refinedCost p d T a z M I J ≤
      exp 2*n^2 * ((2*M*exp 1)^r * exp (-n*(1-U))) * markSquare h E D := by
  intro n r h U E D
  have e : (2*M*exp 1)^r = (2:ℝ)^r * M^r * exp (r:ℝ) := by
    rw [mul_pow,mul_pow,← exp_natCast_mul,mul_one]
  rw [e]
  by_cases h1 : h = 1
  · have l : refinedCost p d T a z M I J ≤ mixedCost p d T a z M I J := by
      unfold refinedCost
      dsimp only
      rw [ite_eq_left h1.le]
      exact min_le_right _ _
    refine l.trans_eq ?_
    change 2^r * (M^r * exp (2+(r:ℝ)-n*(1-U)) * (2*(n*E)*(n*D))) = _
    rw [sub_eq_add_neg,exp_add,exp_add,neg_mul,markSquare,ite_eq_left h1]
    ring
  · refine (refined_le p T a z M I J).trans_eq ?_
    change 2^r * (M^r * exp (2+(r:ℝ)-n*(1-U)) * (n*D)^2) = _
    rw [sub_eq_add_neg,exp_add,exp_add,neg_mul,markSquare,ite_eq_right h1]
    ring

theorem graded_mark (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z : ℝ) {M ρ y : ℝ} (hm : 1 ≤ M) (hy : 0 ≤ y) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    {I J : Finset (Option C)} (si : I ∈ starSets a.1) (sj : J ∈ starSets a.2)
    (avoid : (2*M*exp 1)^(I.card+J.card) *
        exp (-((d+1:ℕ):ℝ)*(1-pinAvoid p T a z I J)) ≤ (y*ρ)^(I.card+J.card)) :
    refinedCost p d T a z M I J ≤ exp 2*((d+1:ℕ):ℝ)^2 * ρ^(pairDegree a) *
      (y^(I.card+J.card) * ((bareGradient p T a I J)^2 + ρ^2*(pinGradient p T a M I J)^2)) := by
  have deg : pairDegree a + (hardCount a.1 I + hardCount a.2 J) ≤ I.card+J.card := by
    have u := star_count _ si
    have v := star_count _ sj
    unfold pairDegree
    omega
  have n : 0 ≤ bareGradient p T a I J := abs_nonneg _
  have m : 0 ≤ pinGradient p T a M I J := charge_nonneg _ _ _ _ _ hm
  have nn : 0 ≤ markSquare (hardCount a.1 I + hardCount a.2 J) (bareGradient p T a I J)
      (pinGradient p T a M I J) := by unfold markSquare; split <;> positivity
  have l := mark_square_bound n m lo hi deg (no_hard_pin p T a hm I J)
  refine (refined_mark p d T a z M I J).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left avoid
    (show 0 ≤ exp 2*((d+1:ℕ):ℝ)^2 by positivity)) nn).trans ?_
  rw [mul_pow y ρ,mul_assoc (exp 2*((d+1:ℕ):ℝ)^2),mul_assoc (y^(I.card+J.card))]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l
    (pow_nonneg hy _)) (show 0 ≤ exp 2*((d+1:ℕ):ℝ)^2 by positivity)) ?_
  exact le_of_eq (by ring)

end Response.Regular
