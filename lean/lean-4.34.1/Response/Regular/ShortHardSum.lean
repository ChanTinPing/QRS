module

public import Response.Regular.ShortCross
public import Response.Regular.ShortHardMark
public import Response.Regular.ShortSum
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem short_hard_sum (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (hard : hardPair a = true) (zero : ∑ b, rowShift p T a b = 0)
    (z : ℝ) {M ρ y b h : ℝ} (hm : 1 ≤ M) (hy : 0 ≤ y) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (hn : 0 ≤ h) (q : ℕ)
    (good : RegularInput a (bareInput p T a z) b h)
    (rate : 2*M*exp 1 * exp (-((d+1:ℕ):ℝ)*(b-(q:ℝ)/4*h)) ≤ y*ρ)
    (P Q : Finset (Option C) → Finset (Option C) → ℝ)
    (np : ∀ I J, 0 ≤ P I J) (nq : ∀ I J, 0 ≤ Q I J)
    (bound : ∀ I ∈ starSets a.1, ∀ J ∈ starSets a.2,
      bareGradient p T a I J ≤ P I J ∧ pinGradient p T a M I J ≤ Q I J) :
    let S := hardSet C
    let E := subMean S S y (shortCross q P Q)
    let D := subMean S S y (shortSq q Q)
    (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
      if I.card+J.card ≤ q then refinedCost p d T a z M I J else 0) ≤
      exp 2*((d+1:ℕ):ℝ)^2 * (2*ρ*E + ρ^2 * D) := by
  intro S E D
  let F := shortCross q P Q
  let G := shortSq q Q
  let L := exp 2*((d+1:ℕ):ℝ)^2
  have n (I J : Finset (Option C)) : 0 ≤ L * (y^(I.card+J.card) * (2*ρ*F I J + ρ^2 * G I J)) := by
    have hp := np I J
    have hq := nq I J
    unfold F G L shortCross shortSq
    split <;> positivity
  change _ ≤ L * (2*ρ*subMean S S y F + ρ^2 * subMean S S y G)
  rw [← subMean_mul,← subMean_mul,← subMean_add]
  unfold subMean
  simp only [Finset.mul_sum]
  refine star_sum_extend a _ _ n ?_
  intro I i J j
  unfold F G shortCross shortSq
  split
  next few =>
    obtain ⟨l,r⟩ := bound I i J j
    refine (short_hard_mark p d T a hard zero z hm hy lo hi hn q good rate i j few).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hy _))
      (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul l r (charge_nonneg _ _ _ _ _ hm) (np I J))
      (by positivity : 0 ≤ 2*ρ)) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (charge_nonneg _ _ _ _ _ hm) r _) (sq_nonneg _))
  next => simp

end Response.Regular
