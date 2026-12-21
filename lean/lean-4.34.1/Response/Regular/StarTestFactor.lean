module

public import Response.Regular.PairWeight
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def starTest (T : Labels C → Labels C → ℝ) (z : ℝ) (a : Labels C) (x : StarPair C (d+1)) :=
  if (signal x.1,signal x.2) = a then
    ∏ i, (1+z*(T (doublePort x i).1 (doublePort x i).2 - 1)) else 0

def slotShift (p : ℝ) (T : Labels C → Labels C → ℝ) (a b : Labels C) (s t : Bool) :=
  letterBase p a b * (T (mask a (s,t)) b - 1)

theorem star_test_factor (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (z : ℝ) (a : Labels C) (x : Fin (d+1) → Labels C) :
    let y := unzipLetters C (d+1) x
    let R := starRule (Fin (d+1)) a.1
    let S := starRule (Fin (d+1)) a.2
    productStars p y * starTest T z a y =
    pairScale p (d+1) a * (R.event y.1 * S.event y.2 *
      ∏ i, (letterBase p a (x i) + z*slotShift p T a (x i) (R.mark y.1 i) (S.mark y.2 i))) := by
  intro y R S
  let m := fun i => mask a (R.mark y.1 i,S.mark y.2 i)
  let f := fun i => 1+z*(T (m i) (x i)-1)
  have g (i) :
      letterBase p a (x i) + z*slotShift p T a (x i) (R.mark y.1 i) (S.mark y.2 i) =
      letterBase p a (x i) * f i := by
    unfold slotShift f m
    ring
  simp_rw [g]
  rw [Finset.prod_mul_distrib,← mul_assoc (R.event _ * S.event _),← mul_assoc,← pair_weight hp hq a x]
  unfold starTest
  change _ = (if (signal y.1,signal y.2) = a then productStars p y else 0) * _
  by_cases u : (signal y.1,signal y.2) = a
  · rw [ite_eq_left u,ite_eq_left u]
    by_cases n : productStars p y = 0
    · simp [n]
    have v (b : Fin (d+1) → Option C) (w : starLaw p b ≠ 0) :
        1 ≤ (absent (hardSet C) b).card := by
      by_contra l
      exact w (by simp [starLaw,l])
    have h₁ := (gives_valid y.1 a.1).mpr
      ⟨v _ (left_ne_zero_of_mul n),congrArg Prod.fst u⟩
    have h₂ := (gives_valid y.2 a.2).mpr
      ⟨v _ (right_ne_zero_of_mul n),congrArg Prod.snd u⟩
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : (doublePort y i).1 = m i :=
      Prod.ext (star_mark _ i _ h₁) (star_mark _ i _ h₂)
    rw [e]
    rfl
  · rw [ite_eq_right u,ite_eq_right u,mul_zero,zero_mul]

end Response.Regular
