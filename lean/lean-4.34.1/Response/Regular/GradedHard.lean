module

public import Response.Regular.GradedMark
public import Response.Regular.SwitchLines
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem hard_mark_square {r : ℕ} {E D ρ : ℝ} (he : 0 ≤ E) (hd : 0 ≤ D)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (zero : r = 0 → D = 0) :
    ρ^r * markSquare r E D ≤ 2*ρ*(E*D) + ρ^2*D^2 := by
  by_cases h0 : r = 0
  · simp [markSquare,zero h0]
  by_cases h1 : r = 1
  · simp only [h1,markSquare,pow_one,↓reduceIte]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  simp only [markSquare,h1,↓reduceIte]
  exact le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one lo hi (by omega)) (sq_nonneg _))

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem graded_hard (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (hard : hardPair a = true) (zero : ∑ b, rowShift p T a b = 0)
    (z : ℝ) {M ρ y : ℝ} (hm : 1 ≤ M) (hy : 0 ≤ y) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (I J : Finset (Option C))
    (avoid : (2*M*exp 1)^(I.card+J.card) *
        exp (-((d+1:ℕ):ℝ)*(1-pinAvoid p T a z I J)) ≤ (y*ρ)^(I.card+J.card)) :
    let E := bareGradient p T a I J
    let D := pinGradient p T a M I J
    refinedCost p d T a z M I J ≤ exp 2*((d+1:ℕ):ℝ)^2 *
      (y^(I.card+J.card) * (2*ρ*(E*D) + ρ^2*D^2)) := by
  intro E D
  have eq : hardCount a.1 I + hardCount a.2 J = I.card+J.card := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> simp [hardPair,hardCount] at hard ⊢
  have n : 0 ≤ E := abs_nonneg _
  have m : 0 ≤ D := charge_nonneg _ _ _ _ _ hm
  have l : I.card+J.card = 0 → D = 0 := by
    intro h
    have u := no_hard_pin p T a hm I J (eq.trans h)
    have e : E = 0 := by
      have r := Finset.card_eq_zero.mp (show I.card = 0 by omega)
      have s := Finset.card_eq_zero.mp (show J.card = 0 by omega)
      simp only [E,r,s,bareGradient,retainedSite,Finset.notMem_empty,or_self,↓reduceIte]
      exact congrArg abs zero |>.trans abs_zero
    exact le_antisymm (u.trans_eq e) m
  have b := hard_mark_square n m lo hi l
  have nn : 0 ≤ markSquare (I.card+J.card) E D := by unfold markSquare; split <;> positivity
  refine (refined_mark p d T a z M I J).trans ?_
  rw [eq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left avoid
    (show 0 ≤ exp 2*((d+1:ℕ):ℝ)^2 by positivity)) nn).trans ?_
  rw [mul_pow y ρ,mul_assoc (exp 2*((d+1:ℕ):ℝ)^2),mul_assoc (y^(I.card+J.card))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (pow_nonneg hy _)) (by positivity)

end Response.Regular
